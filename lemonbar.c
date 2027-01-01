// vim:sw=4:ts=4:et:
#define _GNU_SOURCE
#include <ctype.h>
#include <errno.h>
#include <getopt.h>
#include <math.h>
#include <poll.h>
#include <signal.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <xcb/xcb.h>
#include <xcb/xcbext.h>
#if WITH_XINERAMA
#include <xcb/xinerama.h>
#endif
#include <xcb/randr.h>
#include <xcb/render.h>
#include <xcb/xcb_ewmh.h>
#include <xcb/xcb_renderutil.h>

#include <X11/Xft/Xft.h>
#include <X11/Xlib-xcb.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

// Here pet  dragons

#define max(a, b) ((a) > (b) ? (a) : (b))
#define min(a, b) ((a) < (b) ? (a) : (b))
#define indexof(c, s) (strchr((s), (c)) - (s))

typedef struct font_t {
  xcb_font_t ptr;
  xcb_charinfo_t *width_lut;

  XftFont *xft_ft;

  int ascent;

  int descent, height, width;
  uint16_t char_max;
  uint16_t char_min;
} font_t;

typedef struct monitor_t {
  char *name;
  int x, y, width, depth;
  xcb_window_t window;
  xcb_pixmap_t pixmap;
  struct monitor_t *prev, *next;
} monitor_t;

typedef struct area_t {
  unsigned int begin : 16;
  unsigned int end : 16;
  bool active : 1;
  int align : 3;
  unsigned int button : 3;
  xcb_window_t window;
  char *cmd;
} area_t;

typedef union rgba_t {
  struct {
    uint8_t b;
    uint8_t g;
    uint8_t r;
    uint8_t a;
  };
  uint32_t v;
} rgba_t;

typedef struct area_stack_t {
  int at, max;
  area_t *area;
} area_stack_t;

enum {
  ATTR_OVERL = (1 << 0),
  ATTR_UNDERL = (1 << 1),
};

enum { ALIGN_L = 0, ALIGN_C, ALIGN_R };

enum { GC_DRAW = 0, GC_CLEAR, GC_ATTR, GC_MAX };

/* bounds the per-font y-offset table (-o); font_list itself is dynamic */
#define MAX_FONT_COUNT 8

static Display *dpy;
static xcb_connection_t *c;
static xcb_ewmh_connection_t *ewmh;

static xcb_screen_t *scr;
static int scr_nbr = 0;

static xcb_gcontext_t gc[GC_MAX];
static xcb_visualid_t visual;
static Visual *visual_ptr;
static xcb_colormap_t colormap;

static monitor_t *monhead, *montail;
static font_t **font_list = NULL;
static int font_count = 0;
static int font_index = -1;
static int offsets_y[MAX_FONT_COUNT];
static int offset_y_count = 0;
static int offset_y_index = 0;

static uint32_t attrs = 0;
static bool dock = false;
static bool topbar = true;
static int rotate_text = 0; // not rotated (0), 90deg (1), -90deg (2)
static int bw = -1, bh = -1, bx = 0, by = 0;
static int bu = 1; // Underline height
static rgba_t fgc, bgc, ugc;
static rgba_t dfgc, dbgc, dugc;
static area_stack_t area_stack;

static xcb_atom_t atom_net_client_list = XCB_NONE;
static xcb_atom_t atom_net_current_desktop = XCB_NONE;
static xcb_atom_t atom_net_wm_desktop = XCB_NONE;
static xcb_atom_t atom_net_wm_state = XCB_NONE;
static xcb_atom_t atom_net_wm_state_fullscreen = XCB_NONE;
static bool fullscreen_active = false;

static XftColor sel_fg;
static XftDraw *xft_draw;

/* Vertical upright text: when the pixmap is rotated for a vertical bar,
   glyphs would end up sideways.  Instead each glyph is rendered into a
   scratch pixmap, rotated back in software, and blitted into the bar
   pixmap so it appears upright (like stacked horizontal lines). */
#define VERT_TMP 192
#define VERT_OX 48
#define VERT_OY 168
static xcb_pixmap_t vert_tmp;
static int vert_bpp;
static uint8_t *vert_img[2];

void fill_rect(xcb_drawable_t d, xcb_gcontext_t _gc, int x, int y, int width,
               int height);
int xft_char_width(uint32_t ch, font_t *cur_font);
int shift(monitor_t *mon, int x, int align, int w);
void draw_lines(monitor_t *mon, int x, int w);

static int pixmap_bpp(xcb_connection_t *conn, uint8_t depth) {
  xcb_format_t *fmt;
  xcb_format_iterator_t it =
      xcb_setup_pixmap_formats_iterator(xcb_get_setup(conn));
  int bpp = (depth + 7) / 8;
  for (; it.rem; xcb_format_next(&it)) {
    fmt = it.data;
    if (fmt->depth == depth) {
      bpp = fmt->bits_per_pixel / 8;
      break;
    }
  }
  return bpp;
}

/* rotate a VERT_TMP x VERT_TMP bitmap; dir > 0 = clockwise on screen */
static void vert_rotate(const uint8_t *src, uint8_t *dst, int dir) {
  for (int y = 0; y < VERT_TMP; y++)
    for (int x = 0; x < VERT_TMP; x++) {
      int nx = dir > 0 ? VERT_TMP - 1 - y : y;
      int ny = dir > 0 ? x : VERT_TMP - 1 - x;
      memcpy(dst + ((size_t)ny * VERT_TMP + nx) * vert_bpp,
             src + ((size_t)y * VERT_TMP + x) * vert_bpp, vert_bpp);
    }
}

/* cached rotated glyph: render each (font, codepoint, colors) once into a
   small pixmap, then reuse it with a single server-side CopyArea */
#define VERT_GLYPH_CACHE 1024
typedef struct {
  font_t *font;
  uint32_t ch;
  uint32_t fg, bg;
  xcb_pixmap_t pm;
  int w, h;       // rotated crop: w along internal x (screen y), h along internal y
  int off_x, off_y; // ink bbox relative to Xft pen/baseline in upright coordinates
} vert_glyph_t;
static vert_glyph_t vert_glyphs[VERT_GLYPH_CACHE];
static int vert_glyph_count;

/* render ch into the scratch pixmap, locate its ink box relative to the
   pen/baseline, then rotate it and return the crop rectangle in vert_img[1] */
static int vert_prepare(monitor_t *mon, font_t *f, uint32_t ch, int *x0,
                        int *y0, int *w, int *h, int *off_x, int *off_y) {
  if (!vert_tmp) {
    vert_tmp = xcb_generate_id(c);
    xcb_create_pixmap(c, mon->depth, vert_tmp, mon->window, VERT_TMP,
                      VERT_TMP);
    vert_bpp = pixmap_bpp(c, mon->depth);
    vert_img[0] = malloc((size_t)VERT_TMP * VERT_TMP * vert_bpp);
    vert_img[1] = malloc((size_t)VERT_TMP * VERT_TMP * vert_bpp);
  }

  /* paint with the bar background so antialiased edges blend correctly */
  fill_rect(vert_tmp, gc[GC_CLEAR], 0, 0, VERT_TMP, VERT_TMP);
  /* XCB and Xlib keep separate output buffers on the same socket: the
     clear must reach the server before the Xft draw below, and the draw
     must complete before the xcb_get_image readback. */
  xcb_flush(c);
  XftDraw *td = XftDrawCreate(dpy, vert_tmp, visual_ptr, colormap);
  if (td) {
    FcChar32 ucs = ch;
    XftDrawString32(td, &sel_fg, f->xft_ft, VERT_OX, VERT_OY, &ucs, 1);
    XftDrawDestroy(td);
  }
  XSync(dpy, False);

  xcb_get_image_cookie_t gcookie =
      xcb_get_image(c, XCB_IMAGE_FORMAT_Z_PIXMAP, vert_tmp, 0, 0, VERT_TMP,
                    VERT_TMP, ~0u);
  xcb_get_image_reply_t *greply = xcb_get_image_reply(c, gcookie, NULL);
  if (!greply)
    return 0;
  memcpy(vert_img[0], xcb_get_image_data(greply),
         (size_t)VERT_TMP * VERT_TMP * vert_bpp);
  free(greply);

  /* locate the ink bounding box in upright scratch coordinates; pixel
     (0,0) is guaranteed background */
  const uint8_t *bg = vert_img[0];
  int sx0 = VERT_TMP, sy0 = VERT_TMP, sx1 = -1, sy1 = -1;
  for (int yy = 0; yy < VERT_TMP; yy++)
    for (int xx = 0; xx < VERT_TMP; xx++) {
      const uint8_t *px = vert_img[0] + ((size_t)yy * VERT_TMP + xx) * vert_bpp;
      if (memcmp(px, bg, vert_bpp)) {
        if (xx < sx0)
          sx0 = xx;
        if (xx > sx1)
          sx1 = xx;
        if (yy < sy0)
          sy0 = yy;
        if (yy > sy1)
          sy1 = yy;
      }
    }
  if (sx1 < 0)
    return 0;

  *off_x = sx0 - VERT_OX;
  *off_y = sy0 - VERT_OY;

  vert_rotate(vert_img[0], vert_img[1], -1);

  /* rotated ink bounds: rx = sy, ry = VERT_TMP-1-sx */
  *x0 = sy0;
  *y0 = VERT_TMP - 1 - sx1;
  *w = sy1 - sy0 + 1;
  *h = sx1 - sx0 + 1;
  return 1;
}

static vert_glyph_t *vert_get_glyph(monitor_t *mon, font_t *f, uint32_t ch) {
  for (int i = 0; i < vert_glyph_count; i++) {
    vert_glyph_t *g = &vert_glyphs[i];
    if (g->font == f && g->ch == ch && g->fg == fgc.v && g->bg == bgc.v)
      return g;
  }
  if (vert_glyph_count >= VERT_GLYPH_CACHE)
    return NULL;

  int x0, y0, w, h, off_x, off_y;
  if (!vert_prepare(mon, f, ch, &x0, &y0, &w, &h, &off_x, &off_y))
    return NULL;

  vert_glyph_t *g = &vert_glyphs[vert_glyph_count];
  g->pm = xcb_generate_id(c);
  xcb_create_pixmap(c, mon->depth, g->pm, mon->window, w, h);
  size_t rowbytes = (size_t)w * vert_bpp;
  uint8_t *buf = malloc(rowbytes * h);
  if (!buf)
    return NULL;
  for (int yy = 0; yy < h; yy++)
    memcpy(buf + (size_t)yy * rowbytes,
           vert_img[1] + ((size_t)(y0 + yy) * VERT_TMP + x0) * vert_bpp,
           rowbytes);
  xcb_put_image(c, XCB_IMAGE_FORMAT_Z_PIXMAP, g->pm, gc[GC_DRAW], w, h, 0, 0,
                0, mon->depth, rowbytes * h, buf);
  free(buf);

  g->font = f;
  g->ch = ch;
  g->fg = fgc.v;
  g->bg = bgc.v;
  g->w = w;
  g->h = h;
  g->off_x = off_x;
  g->off_y = off_y;
  vert_glyph_count++;
  return g;
}

static void vert_blit(monitor_t *mon, vert_glyph_t *g, int dx, int dy) {
  int sx = 0, sy = 0, rw = g->w, rh = g->h;
  if (dx < 0) {
    sx = -dx;
    rw += dx;
    dx = 0;
  }
  if (dy < 0) {
    sy = -dy;
    rh += dy;
    dy = 0;
  }
  if (dx + rw > mon->width)
    rw = mon->width - dx;
  if (dy + rh > bh)
    rh = bh - dy;
  if (rw <= 0 || rh <= 0)
    return;
  xcb_copy_area(c, g->pm, mon->pixmap, gc[GC_DRAW], sx, sy, dx, dy, rw, rh);
}

/* place glyph at an Xft pen (horizontal screen x) and baseline (screen y) */
static void vert_blit_pen(monitor_t *mon, vert_glyph_t *g, int pen_x,
                          int baseline_y) {
  int dx = baseline_y + g->off_y;
  int dy = (bh - 1) - (pen_x + g->off_x + g->h - 1);
  vert_blit(mon, g, dx, dy);
}

/* render a horizontal run of text (like eww's stacked lines): glyphs
   advance along the pixmap's short axis so they appear side by side
   on screen.  Advances one vertical cell. */
static int vert_draw_hstr(monitor_t *mon, font_t *f, int x, int align,
                          const char *str, int len) {
  int cw = f->xft_ft->height;
  uint32_t chars[128];
  int advs[128];
  int n = 0, wsum = 0;
  const char *p = str, *end = str + len;

  while (p < end && n < 128) {
    const uint8_t *utf = (const uint8_t *)p;
    FcChar32 ucs;
    int nb = 1;
    if (utf[0] < 0x80)
      ucs = utf[0];
    else if ((utf[0] & 0xe0) == 0xc0 && p + 1 < end) {
      ucs = (utf[0] & 0x1f) << 6 | (utf[1] & 0x3f);
      nb = 2;
    } else if ((utf[0] & 0xf0) == 0xe0 && p + 2 < end) {
      ucs = (utf[0] & 0xf) << 12 | (utf[1] & 0x3f) << 6 | (utf[2] & 0x3f);
      nb = 3;
    } else if ((utf[0] & 0xf8) == 0xf0 && p + 3 < end) {
      ucs = (utf[0] & 0x7) << 18 | (utf[1] & 0x3f) << 12 |
            (utf[2] & 0x3f) << 6 | (utf[3] & 0x3f);
      nb = 4;
    } else {
      ucs = 0xfffd;
    }
    p += nb;
    chars[n] = ucs;
    advs[n] = xft_char_width(ucs, f);
    wsum += advs[n];
    n++;
  }
  if (!n)
    return 0;

  x = shift(mon, x, align, cw);
  /* center the run across the bar width; screen-x is the pixmap's y axis
     reversed, so place each glyph by its Xft pen and baseline */
  int run_left = (bh - wsum) / 2;
  int baseline_y = x + (cw + f->xft_ft->ascent - f->xft_ft->descent) / 2;
  int cum = 0;
  for (int i = 0; i < n; i++) {
    vert_glyph_t *g = vert_get_glyph(mon, f, chars[i]);
    if (g)
      vert_blit_pen(mon, g, run_left + cum, baseline_y);
    cum += advs[i];
  }
  draw_lines(mon, x, cw);
  return cw;
}

static void vert_draw_char(monitor_t *mon, font_t *f, int x, int cw,
                           uint32_t ch) {
  vert_glyph_t *g = vert_get_glyph(mon, f, ch);
  if (!g)
    return;
  /* center the glyph's ink box inside its cell */
  vert_blit(mon, g, x + (cw - g->w) / 2, bh / 2 - g->h / 2);
}


// rotation part from venam's fork
xcb_render_fixed_t float_to_fixed(float f) { return f * 0x10000; }

xcb_rectangle_t get_drawable_size(xcb_connection_t *c,
                                  xcb_drawable_t drawable) {
  xcb_get_geometry_cookie_t cookie;
  xcb_generic_error_t *e;
  xcb_get_geometry_reply_t *geom;
  xcb_rectangle_t sizes;

  cookie = xcb_get_geometry(c, drawable);
  geom = xcb_get_geometry_reply(c, cookie, &e);

  sizes.width = geom->width;
  sizes.height = geom->height;
  sizes.x = geom->x;
  sizes.y = geom->y;

  free(geom);

  return sizes;
}

uint8_t get_drawable_depth(xcb_connection_t *c, xcb_drawable_t drawable) {
  xcb_get_geometry_cookie_t cookie;
  xcb_generic_error_t *e;
  xcb_get_geometry_reply_t *geom;
  uint8_t depth = 0;

  cookie = xcb_get_geometry(c, drawable);
  geom = xcb_get_geometry_reply(c, cookie, &e);
  depth = geom->depth;
  free(geom);

  return depth;
}

void rotate_pixmap(xcb_connection_t *c, xcb_pixmap_t from, xcb_pixmap_t to,
                   xcb_render_pictformat_t fmtid) {
  xcb_render_picture_t picture, pic_mask, back_pix;
  xcb_render_transform_t transform;

  double angle = M_PI / 180;
  if (rotate_text == 1) {
    angle *= 90;
  } else {
    angle *= -90;
  }
  double sina = sin(angle);
  double cosa = cos(angle);
  uint32_t values[2];
  xcb_rectangle_t p_size;

  // create the picture with its attribute and format
  picture = xcb_generate_id(c);
  pic_mask = xcb_generate_id(c);
  back_pix = xcb_generate_id(c);
  values[0] = XCB_RENDER_POLY_MODE_IMPRECISE;
  values[1] = XCB_RENDER_POLY_EDGE_SMOOTH;

  xcb_render_create_picture_checked(c,
                                    picture, // pid
                                    from,    // drawable from the user
                                    fmtid,   // format
                                    XCB_RENDER_CP_POLY_MODE |
                                        XCB_RENDER_CP_POLY_EDGE,
                                    values); // make it smooth

  xcb_render_create_picture_checked(c,
                                    pic_mask, // pid
                                    to,       // drawable from the user
                                    fmtid,    // format
                                    XCB_RENDER_CP_POLY_MODE |
                                        XCB_RENDER_CP_POLY_EDGE,
                                    values); // make it smooth

  xcb_render_create_picture_checked(c,
                                    back_pix, // pid
                                    to,       // drawable from the user
                                    fmtid,    // format
                                    XCB_RENDER_CP_POLY_MODE |
                                        XCB_RENDER_CP_POLY_EDGE,
                                    values); // make it smooth

  transform.matrix11 = float_to_fixed(cosa);
  transform.matrix12 = float_to_fixed(sina);
  transform.matrix13 = float_to_fixed(0.0);

  transform.matrix21 = float_to_fixed(-sina);
  transform.matrix22 = float_to_fixed(cosa);
  transform.matrix23 = float_to_fixed(0.0);

  transform.matrix31 = float_to_fixed(0.0);
  transform.matrix32 = float_to_fixed(0.0);
  transform.matrix33 = float_to_fixed(1.0);

  xcb_render_set_picture_transform_checked(c, picture, transform);

  p_size = get_drawable_size(c, to);

  xcb_render_composite_checked(
      c, XCB_RENDER_PICT_OP_SRC, picture, pic_mask, back_pix,
      (rotate_text == 2 ? 0 : -p_size.width), // shifted by
      (rotate_text == 1 ? 0 : -p_size.height), 0, 0, 0, 0, p_size.width,
      p_size.height);
}

void update_gc(void) {
  xcb_change_gc(c, gc[GC_DRAW], XCB_GC_FOREGROUND, (const uint32_t[]){fgc.v});
  xcb_change_gc(c, gc[GC_CLEAR], XCB_GC_FOREGROUND, (const uint32_t[]){bgc.v});
  xcb_change_gc(c, gc[GC_ATTR], XCB_GC_FOREGROUND, (const uint32_t[]){ugc.v});
  XftColorFree(dpy, visual_ptr, colormap, &sel_fg);
  char color[] = "#ffffff";
  uint32_t nfgc = fgc.v & 0x00ffffff;
  snprintf(color, sizeof(color), "#%06X", nfgc);
  if (!XftColorAllocName(dpy, visual_ptr, colormap, color, &sel_fg)) {
    fprintf(stderr, "Couldn't allocate xft font color '%s'\n", color);
  }
}

void fill_gradient(xcb_drawable_t d, int x, int y, int width, int height,
                   rgba_t start, rgba_t stop) {
  float i;
  const int K = 25; // The number of steps

  for (i = 0.; i < 1.; i += (1. / K)) {
    // Perform the linear interpolation magic
    unsigned int rr = i * stop.r + (1. - i) * start.r;
    unsigned int gg = i * stop.g + (1. - i) * start.g;
    unsigned int bb = i * stop.b + (1. - i) * start.b;

    // The alpha is ignored here
    rgba_t step = {
        .r = rr,
        .g = gg,
        .b = bb,
        .a = 255,
    };

    xcb_change_gc(c, gc[GC_DRAW], XCB_GC_FOREGROUND,
                  (const uint32_t[]){step.v});
    xcb_poly_fill_rectangle(
        c, d, gc[GC_DRAW], 1,
        (const xcb_rectangle_t[]){{x, i * bh, width, bh / K + 1}});
  }

  xcb_change_gc(c, gc[GC_DRAW], XCB_GC_FOREGROUND, (const uint32_t[]){fgc.v});
}

void fill_rect(xcb_drawable_t d, xcb_gcontext_t _gc, int x, int y, int width,
               int height) {
  xcb_poly_fill_rectangle(c, d, _gc, 1,
                          (const xcb_rectangle_t[]){{x, y, width, height}});
}

// Apparently xcb cannot seem to compose the right request for this call, hence
// we have to do it by ourselves. The funcion is taken from 'wmdia'
// (http://wmdia.sourceforge.net/)
xcb_void_cookie_t xcb_poly_text_16_simple(xcb_connection_t *c,
                                          xcb_drawable_t drawable,
                                          xcb_gcontext_t gc, int16_t x,
                                          int16_t y, uint32_t len,
                                          const uint16_t *str) {
  static const xcb_protocol_request_t xcb_req = {
      5,                // count
      0,                // ext
      XCB_POLY_TEXT_16, // opcode
      1                 // isvoid
  };
  struct iovec xcb_parts[7];
  uint8_t xcb_lendelta[2];
  xcb_void_cookie_t xcb_ret;
  xcb_poly_text_8_request_t xcb_out;

  xcb_out.pad0 = 0;
  xcb_out.drawable = drawable;
  xcb_out.gc = gc;
  xcb_out.x = x;
  xcb_out.y = y;

  xcb_lendelta[0] = len;
  xcb_lendelta[1] = 0;

  xcb_parts[2].iov_base = (char *)&xcb_out;
  xcb_parts[2].iov_len = sizeof(xcb_out);
  xcb_parts[3].iov_base = 0;
  xcb_parts[3].iov_len = -xcb_parts[2].iov_len & 3;

  xcb_parts[4].iov_base = xcb_lendelta;
  xcb_parts[4].iov_len = sizeof(xcb_lendelta);
  xcb_parts[5].iov_base = (char *)str;
  xcb_parts[5].iov_len = len * sizeof(int16_t);

  xcb_parts[6].iov_base = 0;
  xcb_parts[6].iov_len = -(xcb_parts[4].iov_len + xcb_parts[5].iov_len) & 3;

  xcb_ret.sequence = xcb_send_request(c, 0, xcb_parts + 2, &xcb_req);

  return xcb_ret;
}

int xft_char_width(uint32_t ch, font_t *cur_font) {
  if (!cur_font->xft_ft)
    return 0;
  XGlyphInfo gi;
  FT_UInt glyph = XftCharIndex(dpy, cur_font->xft_ft, (FcChar32)ch);
  if (!glyph)
    return 0;
  XftFontLoadGlyphs(dpy, cur_font->xft_ft, FcFalse, &glyph, 1);
  XftGlyphExtents(dpy, cur_font->xft_ft, &glyph, 1, &gi);
  XftFontUnloadGlyphs(dpy, cur_font->xft_ft, &glyph, 1);
  return gi.xOff;
}

int shift(monitor_t *mon, int x, int align, int ch_width) {
  switch (align) {
  case ALIGN_C:
    xcb_copy_area(c, mon->pixmap, mon->pixmap, gc[GC_DRAW],
                  mon->width / 2 - x / 2, 0,
                  mon->width / 2 - (x + ch_width) / 2, 0, x, bh);
    x = mon->width / 2 - (x + ch_width) / 2 + x;
    break;
  case ALIGN_R:
    xcb_copy_area(c, mon->pixmap, mon->pixmap, gc[GC_DRAW], mon->width - x, 0,
                  mon->width - x - ch_width, 0, x, bh);
    x = mon->width - ch_width;
    break;
  }

  /* Draw the background first */
  fill_rect(mon->pixmap, gc[GC_CLEAR], x, 0, ch_width, bh);
  return x;
}

void draw_lines(monitor_t *mon, int x, int w) {
  /* We can render both at the same time */
  if (attrs & ATTR_OVERL)
    fill_rect(mon->pixmap, gc[GC_ATTR], x, 0, w, bu);
  if (attrs & ATTR_UNDERL)
    fill_rect(mon->pixmap, gc[GC_ATTR], x, bh - bu, w, bu);
}

void draw_shift(monitor_t *mon, int x, int align, int w) {
  x = shift(mon, x, align, w);
  draw_lines(mon, x, w);
}

int draw_char(monitor_t *mon, font_t *cur_font, int x, int align, uint32_t ch) {
  int ch_width;

  if (cur_font->xft_ft) {
    ch_width = xft_char_width(ch, cur_font);
  } else {
    ch_width =
        (cur_font->width_lut)
            ? cur_font->width_lut[ch - cur_font->char_min].character_width
            : cur_font->width;
  }

  /* in vertical mode each glyph occupies a cell as tall as the font so
     that upright glyphs get vertical line spacing; font_t->height is
     normalized to the tallest font, so use the font's own Xft height */
  int cw = (rotate_text && cur_font->xft_ft)
               ? cur_font->xft_ft->height
               : ch_width;

  x = shift(mon, x, align, cw);

  int y = bh / 2 + cur_font->height / 2 - cur_font->descent +
          offsets_y[offset_y_index];
  if (cur_font->xft_ft) {
    if (rotate_text) {
      vert_draw_char(mon, cur_font, x, cw, ch);
    } else {
      FcChar32 ucs = ch;
      XftDrawString32(xft_draw, &sel_fg, cur_font->xft_ft, x, y, &ucs, 1);
    }
  } else if (ch <= 0xffff) {
    /* xcb accepts string in UCS-2 BE, so swap */
    uint16_t ch16 = (uint16_t)ch;
    ch16 = (ch16 >> 8) | (ch16 << 8);

    // The coordinates here are those of the baseline
    xcb_poly_text_16_simple(c, mon->pixmap, gc[GC_DRAW], x, y, 1, &ch16);
  }

  draw_lines(mon, x, cw);

  return cw;
}

rgba_t parse_color(const char *str, char **end, const rgba_t def) {
  int string_len;
  char *ep;

  if (!str)
    return def;

  // Reset
  if (str[0] == '-') {
    if (end)
      *end = (char *)str + 1;

    return def;
  }

  // Hex representation
  if (str[0] != '#') {
    if (end)
      *end = (char *)str;

    fprintf(stderr, "Invalid color specified\n");
    return def;
  }

  errno = 0;
  rgba_t tmp = (rgba_t)(uint32_t)strtoul(str + 1, &ep, 16);

  if (end)
    *end = ep;

  // Some error checking is definitely good
  if (errno) {
    fprintf(stderr, "Invalid color specified\n");
    return def;
  }

  string_len = ep - (str + 1);

  switch (string_len) {
  case 3:
    // Expand the #rgb format into #rrggbb (aa is set to 0xff)
    tmp.v = (tmp.v & 0xf00) * 0x1100 | (tmp.v & 0x0f0) * 0x0110 |
            (tmp.v & 0x00f) * 0x0011;
  case 6:
    // If the code is in #rrggbb form then assume it's opaque
    tmp.a = 255;
    break;
  case 7:
  case 8:
    // Colors in #aarrggbb format, those need no adjustments
    break;
  default:
    fprintf(stderr, "Invalid color specified\n");
    return def;
  }

  // Premultiply the alpha in
  if (tmp.a) {
    // The components are clamped automagically as the rgba_t is made of uint8_t
    return (rgba_t){
        .r = (tmp.r * tmp.a) / 255,
        .g = (tmp.g * tmp.a) / 255,
        .b = (tmp.b * tmp.a) / 255,
        .a = tmp.a,
    };
  }

  return (rgba_t)0U;
}

void set_attribute(const char modifier, const char attribute) {
  int pos = indexof(attribute, "ou");

  if (pos < 0) {
    fprintf(stderr, "Invalid attribute \"%c\" found\n", attribute);
    return;
  }

  switch (modifier) {
  case '+':
    attrs |= (1u << pos);
    break;
  case '-':
    attrs &= ~(1u << pos);
    break;
  case '!':
    attrs ^= (1u << pos);
    break;
  }
}

area_t *area_get(xcb_window_t win, const int btn, const int x) {
  // Looping backwards ensures that we get the innermost area first
  for (int i = area_stack.at - 1; i >= 0; i--) {
    area_t *a = &area_stack.area[i];
    if (a->window == win && a->button == btn && x >= a->begin && x < a->end)
      return a;
  }
  return NULL;
}

void area_shift(xcb_window_t win, const int align, int delta) {
  if (align == ALIGN_L)
    return;
  if (align == ALIGN_C)
    delta /= 2;

  for (int i = 0; i < area_stack.at; i++) {
    area_t *a = &area_stack.area[i];
    if (a->window == win && a->align == align && !a->active) {
      a->begin -= delta;
      a->end -= delta;
    }
  }
}

bool area_add(char *str, const char *optend, char **end, monitor_t *mon,
              const int x, const int align, const int button) {
  int i;
  char *trail;
  area_t *a;

  // A wild close area tag appeared!
  if (*str != ':') {
    *end = str;

    // Find most recent unclosed area.
    for (i = area_stack.at - 1; i >= 0 && !area_stack.area[i].active; i--)
      ;
    a = &area_stack.area[i];

    // Basic safety checks
    if (!a->cmd || a->align != align || a->window != mon->window) {
      fprintf(stderr, "Invalid geometry for the clickable area\n");
      return false;
    }

    const int size = x - a->begin;

    switch (align) {
    case ALIGN_L:
      a->end = x;
      break;
    case ALIGN_C:
      a->begin = mon->width / 2 - size / 2 + a->begin / 2;
      a->end = a->begin + size;
      break;
    case ALIGN_R:
      // The newest is the rightmost one
      a->begin = mon->width - size;
      a->end = mon->width;
      break;
    }

    a->active = false;
    return true;
  }

  if (area_stack.at + 1 > area_stack.max) {
    fprintf(stderr, "Cannot add any more clickable areas (used %d/%d)\n",
            area_stack.at, area_stack.max);
    return false;
  }
  a = &area_stack.area[area_stack.at++];

  // Found the closing : and check if it's just an escaped one
  for (trail = strchr(++str, ':'); trail && trail[-1] == '\\';
       trail = strchr(trail + 1, ':'))
    ;

  // Find the trailing : and make sure it's within the formatting block, also
  // reject empty commands
  if (!trail || str == trail || trail > optend) {
    *end = str;
    return false;
  }

  *trail = '\0';

  // Sanitize the user command by unescaping all the :
  for (char *needle = str; *needle; needle++) {
    int delta = trail - &needle[1];
    if (needle[0] == '\\' && needle[1] == ':') {
      memmove(&needle[0], &needle[1], delta);
      needle[delta] = 0;
    }
  }

  // This is a pointer to the string buffer allocated in the main
  a->cmd = str;
  a->active = true;
  a->align = align;
  a->begin = x;
  a->window = mon->window;
  a->button = button;

  *end = trail + 1;

  return true;
}

bool font_has_glyph(font_t *font, const uint32_t c) {
  if (font->xft_ft) {
    if (XftCharExists(dpy, font->xft_ft, (FcChar32)c)) {
      return true;
    } else {
      return false;
    }
  }

  if (c > 0xffff || c < font->char_min || c > font->char_max)
    return false;

  if (font->width_lut &&
      font->width_lut[c - font->char_min].character_width == 0)
    return false;

  return true;
}

font_t *select_drawable_font(const uint32_t c) {
  // If the user has specified a font to use, try that first.
  if (font_index != -1 && font_has_glyph(font_list[font_index - 1], c)) {
    offset_y_index = font_index - 1;
    return font_list[font_index - 1];
  }

  // If the end is reached without finding an appropriate font, return NULL.
  // If the font can draw the character, return it.
  for (int i = 0; i < font_count; i++) {
    if (font_has_glyph(font_list[i], c)) {
      offset_y_index = i;
      return font_list[i];
    }
  }
  return NULL;
}

void parse(char *text) {
  font_t *cur_font;
  monitor_t *cur_mon;
  int pos_x, align, button;
  char *p = text, *block_end, *ep;
  rgba_t tmp;

  pos_x = 0;
  align = ALIGN_L;
  cur_mon = monhead;

  // Reset the default color set and attributes so tags cannot leak
  // into the next input line
  bgc = dbgc;
  fgc = dfgc;
  ugc = dugc;
  update_gc();
  attrs = 0;

  // Reset the stack position
  area_stack.at = 0;

  for (monitor_t *m = monhead; m != NULL; m = m->next)
    fill_rect(m->pixmap, gc[GC_CLEAR], 0, 0, m->width, bh);

  /* Create xft drawable */
  if (!(xft_draw = XftDrawCreate(dpy, cur_mon->pixmap, visual_ptr, colormap))) {
    fprintf(stderr, "Couldn't create xft drawable\n");
  }

  for (;;) {
    if (*p == '\0' || *p == '\n')
      break;

    if (p[0] == '%' && p[1] == '{' && (block_end = strchr(p++, '}'))) {
      p++;
      while (p < block_end) {
        int w;
        while (isspace(*p))
          p++;

        switch (*p++) {
        case '+':
          set_attribute('+', *p++);
          break;
        case '-':
          set_attribute('-', *p++);
          break;
        case '!':
          set_attribute('!', *p++);
          break;

        case 'R':
          tmp = fgc;
          fgc = bgc;
          bgc = tmp;
          update_gc();
          break;

        case 'l':
          pos_x = 0;
          align = ALIGN_L;
          break;
        case 'c':
          pos_x = 0;
          align = ALIGN_C;
          break;
        case 'r':
          pos_x = 0;
          align = ALIGN_R;
          break;

        case 'A':
          button = XCB_BUTTON_INDEX_1;
          // The range is 1-5
          if (isdigit(*p) && (*p > '0' && *p < '6'))
            button = *p++ - '0';
          if (!area_add(p, block_end, &p, cur_mon, pos_x, align, button))
            return;
          break;

        case 'B':
          bgc = parse_color(p, &p, dbgc);
          update_gc();
          break;
        case 'F':
          fgc = parse_color(p, &p, dfgc);
          update_gc();
          break;
        case 'U':
          ugc = parse_color(p, &p, dugc);
          update_gc();
          break;

        case 'S': {
          monitor_t *orig_mon = cur_mon;

          switch (*p) {
          case '+': // Next monitor.
            if (cur_mon->next)
              cur_mon = cur_mon->next;
            p += 1;
            break;
          case '-': // Previous monitor.
            if (cur_mon->prev)
              cur_mon = cur_mon->prev;
            p += 1;
            break;
          case 'f': // First monitor.
            cur_mon = monhead;
            p += 1;
            break;
          case 'l': // Last monitor.
            cur_mon = montail ? montail : monhead;
            p += 1;
            break;
          case 'n': { // Named monitor (names are only set with randr -o,
                      // which this build does not support; skip safely)
            const size_t name_len = block_end - (p + 1);
            cur_mon = monhead;
            while (cur_mon) {
              if (cur_mon->name && !strncmp(cur_mon->name, p + 1, name_len) &&
                  cur_mon->name[name_len] == '\0')
                break;
              cur_mon = cur_mon->next;
            }
            if (!cur_mon)
              cur_mon = orig_mon;
            p += 1 + name_len;
          } break;
          case '0' ... '9': // Numbered monitor.
            cur_mon = monhead;
            for (int i = 0; i != *p - '0' && cur_mon->next; i++)
              cur_mon = cur_mon->next;
            p += 1;
            break;
          default:
            fprintf(stderr, "Unknown S specifier '%c'\n", *p++);
            break;
          }

          if (orig_mon != cur_mon) {
            pos_x = 0;
            align = ALIGN_L;
            XftDrawDestroy(xft_draw);
            if (!(xft_draw = XftDrawCreate(dpy, cur_mon->pixmap, visual_ptr,
                                           colormap))) {
              fprintf(stderr, "Couldn't create xft drawable\n");
            }
          }
        } break;
        case 'O':
          errno = 0;
          w = (int)strtoul(p, &p, 10);
          if (errno)
            continue;

          draw_shift(cur_mon, pos_x, align, w);

          pos_x += w;
          area_shift(cur_mon->window, align, w);
          break;

        case 'h':
          /* %{h...}: horizontal run in vertical mode - glyphs advance
             along the bar's short axis so text reads left-to-right */
          if (rotate_text && p < block_end) {
            cur_font = font_index > 0 ? font_list[font_index - 1]
                                      : select_drawable_font((uint8_t)*p);
            if (cur_font && cur_font->xft_ft) {
              w = vert_draw_hstr(cur_mon, cur_font, pos_x, align, p,
                                 block_end - p);
              pos_x += w;
              area_shift(cur_mon->window, align, w);
            }
          }
          p = block_end;
          break;

        case 'T':
          if (*p == '-') { // Reset to automatic font selection
            font_index = -1;
            p++;
            break;
          } else if (isdigit(*p)) {
            font_index = (int)strtoul(p, &ep, 10);
            // User-specified 'font_index' ∊ (0,font_count]
            // Otherwise just fallback to the automatic font selection
            if (!font_index || font_index > font_count) {
              fprintf(stderr, "Invalid font index %d\n", font_index);
              font_index = -1;
            }
            p = ep;
            break;
          } else {
            fprintf(stderr, "Invalid font slot \"%c\"\n",
                    *p++); // Swallow the token
            break;
          }

        // In case of error keep parsing after the closing }
        default:
          p = block_end;
        }
      }
      // Eat the trailing }
      p++;
    } else { // utf-8 -> ucs-4
      // Escaped % symbol, eat the first one
      if (p[0] == '%' && p[1] == '%')
        p++;

      uint8_t *utf = (uint8_t *)p;
      uint32_t ucs;

      // ASCII
      if (utf[0] < 0x80) {
        ucs = utf[0];
        p += 1;
      }
      // Two byte utf8 sequence
      else if ((utf[0] & 0xe0) == 0xc0) {
        ucs = (utf[0] & 0x1f) << 6 | (utf[1] & 0x3f);
        p += 2;
      }
      // Three byte utf8 sequence
      else if ((utf[0] & 0xf0) == 0xe0) {
        ucs = (utf[0] & 0xf) << 12 | (utf[1] & 0x3f) << 6 | (utf[2] & 0x3f);
        p += 3;
      }
      // Four byte utf8 sequence
      else if ((utf[0] & 0xf8) == 0xf0) {
        ucs = (utf[0] & 0x7) << 18 | (utf[1] & 0x3f) << 12 |
              (utf[2] & 0x3f) << 6 | (utf[3] & 0x3f);
        p += 4;
      }
      // Five byte utf8 sequence
      else if ((utf[0] & 0xfc) == 0xf8) {
        ucs = 0xfffd;
        p += 5;
      }
      // Six byte utf8 sequence
      else if ((utf[0] & 0xfe) == 0xfc) {
        ucs = 0xfffd;
        p += 6;
      }
      // Not a valid utf-8 sequence
      else {
        ucs = utf[0];
        p += 1;
      }

      cur_font = select_drawable_font(ucs);
      if (!cur_font)
        continue;

      if (cur_font->ptr)
        xcb_change_gc(c, gc[GC_DRAW], XCB_GC_FONT,
                      (const uint32_t[]){cur_font->ptr});
      int w = draw_char(cur_mon, cur_font, pos_x, align, ucs);

      pos_x += w;
      area_shift(cur_mon->window, align, w);
    }
  }
  XftDrawDestroy(xft_draw);
  /* flush any buffered Xlib requests before the XCB copy/rotate below */
  XSync(dpy, False);
}

void font_load(const char *pattern) {
  xcb_query_font_cookie_t queryreq;
  xcb_query_font_reply_t *font_info;
  xcb_void_cookie_t cookie;
  xcb_font_t font;

  font = xcb_generate_id(c);

  font_t *ret = calloc(1, sizeof(font_t));

  if (!ret)
    return;

  cookie = xcb_open_font_checked(c, font, strlen(pattern), pattern);
  if (!xcb_request_check(c, cookie)) {
    queryreq = xcb_query_font(c, font);
    font_info = xcb_query_font_reply(c, queryreq, NULL);

    ret->xft_ft = NULL;
    ret->ptr = font;
    ret->descent = font_info->font_descent;
    ret->height = font_info->font_ascent + font_info->font_descent;
    ret->width = font_info->max_bounds.character_width;
    ret->char_max = font_info->max_byte1 << 8 | font_info->max_char_or_byte2;
    ret->char_min = font_info->min_byte1 << 8 | font_info->min_char_or_byte2;
    // Copy over the width lut as it's part of font_info
    int lut_size =
        sizeof(xcb_charinfo_t) * xcb_query_font_char_infos_length(font_info);
    if (lut_size) {
      ret->width_lut = malloc(lut_size);
      memcpy(ret->width_lut, xcb_query_font_char_infos(font_info), lut_size);
    }
    free(font_info);
  } else if ((ret->xft_ft = XftFontOpenName(dpy, scr_nbr, pattern))) {
    ret->ptr = 0;
    ret->ascent = ret->xft_ft->ascent;
    ret->descent = ret->xft_ft->descent;
    ret->height = ret->ascent + ret->descent;
  } else {
    fprintf(stderr, "Could not load font %s\n", pattern);
    free(ret);
    return;
  }

  font_list = realloc(font_list, (font_count + 1) * sizeof(font_t *));
  if (!font_list) {
    fprintf(stderr, "Failed to allocate font descriptors\n");
    exit(EXIT_FAILURE);
  }
  font_list[font_count++] = ret;
}

void add_y_offset(int offset) {
  if (offset_y_count >= MAX_FONT_COUNT) {
    fprintf(stderr, "Max offset count reached. Could not set offset \"%d\"\n",
            offset);
    return;
  }

  offsets_y[offset_y_count] = strtol(optarg, NULL, 10);
  if (offset_y_count == 0) {
    for (int i = 1; i < MAX_FONT_COUNT; ++i) {
      offsets_y[i] = offsets_y[0];
    }
  }
  ++offset_y_count;
}

void set_ewmh_atoms(void) {
  xcb_intern_atom_cookie_t *cookie;

  if (dock)
    return;

  ewmh = calloc(1, sizeof(xcb_ewmh_connection_t));
  if (ewmh == NULL) {
    fprintf(stderr, "could not allocate ewmh resource\n");
    return;
  }
  cookie = xcb_ewmh_init_atoms(c, ewmh);
  xcb_ewmh_init_atoms_replies(ewmh, cookie, (void *)0);

  // Prepare the strut array
  for (monitor_t *mon = monhead; mon; mon = mon->next) {
    xcb_ewmh_wm_strut_partial_t strut;
    memset(&strut, 0, sizeof(strut));
    if (rotate_text != 0) {
      strut.left = bh;
      strut.left_start_y = mon->y;
      strut.left_end_y = mon->y + mon->width - 1;
    } else if (topbar) {
      strut.top = bh;
      strut.top_start_x = mon->x;
      strut.top_end_x = mon->x + mon->width - 1;
    } else {
      strut.bottom = bh;
      strut.bottom_start_x = mon->x;
      strut.bottom_end_x = mon->x + mon->width - 1;
    }

    xcb_ewmh_set_wm_window_type(ewmh, mon->window, 1,
                                (xcb_atom_t[]){ewmh->_NET_WM_WINDOW_TYPE_DOCK});
    xcb_ewmh_set_wm_state(ewmh, mon->window, 1,
                          (xcb_atom_t[]){ewmh->_NET_WM_STATE_STICKY});
    xcb_ewmh_set_wm_desktop(ewmh, mon->window, -1);
    xcb_ewmh_set_wm_strut_partial(ewmh, mon->window, strut);
    xcb_ewmh_set_wm_strut(ewmh, mon->window, strut.left, strut.right,
                          strut.top, strut.bottom);
    xcb_ewmh_set_wm_name(ewmh, mon->window, 3, "bar");
  }
  xcb_ewmh_connection_wipe(ewmh);
  free(ewmh);
}

monitor_t *monitor_new(int x, int y, int width, int height) {
  monitor_t *ret;

  ret = calloc(1, sizeof(monitor_t));
  if (!ret) {
    fprintf(stderr, "Failed to allocate new monitor\n");
    exit(EXIT_FAILURE);
  }

  ret->x = x;
  ret->y = (topbar ? by : height - bh - by) + y;
  if (rotate_text == 0) {
    ret->width = width;
  } else {
    // don't shrink the bar when a size is passed
    // when a size isn't specified (==width) use the height instead
    ret->width = (bw == width ? height : bw);
  }
  ret->next = ret->prev = NULL;
  ret->window = xcb_generate_id(c);

  int depth = (visual == scr->root_visual) ? XCB_COPY_FROM_PARENT : 32;
  ret->depth = depth;

  if (rotate_text == 0) {
    xcb_create_window(
        c, depth, ret->window, scr->root, ret->x, ret->y, width, bh, 0,
        XCB_WINDOW_CLASS_INPUT_OUTPUT, visual,
        XCB_CW_BACK_PIXEL | XCB_CW_BORDER_PIXEL | XCB_CW_OVERRIDE_REDIRECT |
            XCB_CW_EVENT_MASK | XCB_CW_COLORMAP,
        (const uint32_t[]){
            bgc.v, bgc.v, dock,
            XCB_EVENT_MASK_EXPOSURE | XCB_EVENT_MASK_BUTTON_PRESS, colormap});
  } else {
    xcb_create_window(
        c, depth, ret->window, scr->root, ret->x, ret->y, bh, ret->width, 0,
        XCB_WINDOW_CLASS_INPUT_OUTPUT, visual,
        XCB_CW_BACK_PIXEL | XCB_CW_BORDER_PIXEL | XCB_CW_OVERRIDE_REDIRECT |
            XCB_CW_EVENT_MASK | XCB_CW_COLORMAP,
        (const uint32_t[]){
            bgc.v, bgc.v, dock,
            XCB_EVENT_MASK_EXPOSURE | XCB_EVENT_MASK_BUTTON_PRESS, colormap});
  }

  ret->pixmap = xcb_generate_id(c);
  if (rotate_text == 0) {
    xcb_create_pixmap(c, depth, ret->pixmap, ret->window, width, bh);
  } else {
    xcb_create_pixmap(c, depth, ret->pixmap, ret->window, ret->width, bh);
  }

  return ret;
}

void monitor_add(monitor_t *mon) {
  if (!monhead) {
    monhead = mon;
  } else if (!montail) {
    montail = mon;
    monhead->next = mon;
    mon->prev = monhead;
  } else {
    mon->prev = montail;
    montail->next = mon;
    montail = montail->next;
  }
}

int rect_sort_cb(const void *p1, const void *p2) {
  const xcb_rectangle_t *r1 = (xcb_rectangle_t *)p1;
  const xcb_rectangle_t *r2 = (xcb_rectangle_t *)p2;

  if (r1->x < r2->x || r1->y + r1->height <= r2->y) {
    return -1;
  }

  if (r1->x > r2->x || r1->y + r1->height > r2->y) {
    return 1;
  }

  return 0;
}

void monitor_create_chain(xcb_rectangle_t *rects, const int num) {
  int i;
  int width = 0, height = 0;
  int left = bx;

  // Sort before use
  qsort(rects, num, sizeof(xcb_rectangle_t), rect_sort_cb);

  for (i = 0; i < num; i++) {
    int h = rects[i].y + rects[i].height;
    // Accumulated width of all monitors
    width += rects[i].width;
    // Get height of screen from y_offset + height of lowest monitor
    if (h >= height)
      height = h;
  }

  if (bw < 0)
    bw = width - bx;

  // Use the first font height as all the font heights have been set to the
  // biggest of the set
  if (bh < 0 || bh > height)
    bh = font_list[0]->height + bu + 2;

  // Check the geometry
  if (rotate_text == 0) {
    if (bx + bw > width || by + bh > height) {
      fprintf(stderr, "The geometry specified doesn't fit the screen!\n");
      exit(EXIT_FAILURE);
    }
  } else {
    if (bx != 0 && (bx + bh > width || by + bw > height)) {
      fprintf(stderr, "The geometry specified doesn't fit the screen!\n");
      exit(EXIT_FAILURE);
    }
  }

  // Left is a positive number or zero therefore monitors with zero width are
  // excluded
  width = bw;
  for (i = 0; i < num; i++) {
    if (rects[i].y + rects[i].height < by)
      continue;
    if (rects[i].width > left) {
      monitor_t *mon =
          monitor_new(rects[i].x + left, rects[i].y,
                      min(width, rects[i].width - left), rects[i].height);

      if (!mon)
        break;

      monitor_add(mon);

      width -= rects[i].width - left;

      // No need to check for other monitors
      if (width <= 0)
        break;
    }

    left -= rects[i].width;

    if (left < 0)
      left = 0;
  }
}

void get_randr_monitors(void) {
  xcb_randr_get_screen_resources_current_reply_t *rres_reply;
  xcb_randr_output_t *outputs;
  int i, j, num, valid = 0;

  rres_reply = xcb_randr_get_screen_resources_current_reply(
      c, xcb_randr_get_screen_resources_current(c, scr->root), NULL);

  if (!rres_reply) {
    fprintf(stderr, "Failed to get current randr screen resources\n");
    return;
  }

  num = xcb_randr_get_screen_resources_current_outputs_length(rres_reply);
  outputs = xcb_randr_get_screen_resources_current_outputs(rres_reply);

  // There should be at least one output
  if (num < 1) {
    free(rres_reply);
    return;
  }

  xcb_rectangle_t rects[num];

  // Get all outputs
  for (i = 0; i < num; i++) {
    xcb_randr_get_output_info_reply_t *oi_reply;
    xcb_randr_get_crtc_info_reply_t *ci_reply;

    oi_reply = xcb_randr_get_output_info_reply(
        c, xcb_randr_get_output_info(c, outputs[i], XCB_CURRENT_TIME), NULL);

    // Output disconnected or not attached to any CRTC ?
    if (!oi_reply || oi_reply->crtc == XCB_NONE ||
        oi_reply->connection != XCB_RANDR_CONNECTION_CONNECTED) {
      free(oi_reply);
      rects[i].width = 0;
      continue;
    }

    ci_reply = xcb_randr_get_crtc_info_reply(
        c, xcb_randr_get_crtc_info(c, oi_reply->crtc, XCB_CURRENT_TIME), NULL);

    free(oi_reply);

    if (!ci_reply) {
      fprintf(stderr, "Failed to get RandR ctrc info\n");
      free(rres_reply);
      return;
    }

    // There's no need to handle rotated screens here (see #69)
    rects[i] = (xcb_rectangle_t){ci_reply->x, ci_reply->y, ci_reply->width,
                                 ci_reply->height};

    free(ci_reply);

    valid++;
  }

  free(rres_reply);

  // Check for clones and inactive outputs
  for (i = 0; i < num; i++) {
    if (rects[i].width == 0)
      continue;

    for (j = 0; j < num; j++) {
      // Does I contain J ?

      if (i != j && rects[j].width) {
        if (rects[j].x >= rects[i].x &&
            rects[j].x + rects[j].width <= rects[i].x + rects[i].width &&
            rects[j].y >= rects[i].y &&
            rects[j].y + rects[j].height <= rects[i].y + rects[i].height) {
          rects[j].width = 0;
          valid--;
        }
      }
    }
  }

  if (valid < 1) {
    fprintf(stderr, "No usable RandR output found\n");
    return;
  }

  xcb_rectangle_t r[valid];

  for (i = j = 0; i < num && j < valid; i++)
    if (rects[i].width != 0)
      r[j++] = rects[i];

  monitor_create_chain(r, valid);
}

#ifdef WITH_XINERAMA
void get_xinerama_monitors(void) {
  xcb_xinerama_query_screens_reply_t *xqs_reply;
  xcb_xinerama_screen_info_iterator_t iter;
  int screens;

  xqs_reply = xcb_xinerama_query_screens_reply(
      c, xcb_xinerama_query_screens_unchecked(c), NULL);

  iter = xcb_xinerama_query_screens_screen_info_iterator(xqs_reply);
  screens = iter.rem;

  xcb_rectangle_t rects[screens];

  // Fetch all the screens first
  for (int i = 0; iter.rem; i++) {
    rects[i].x = iter.data->x_org;
    rects[i].y = iter.data->y_org;
    rects[i].width = iter.data->width;
    rects[i].height = iter.data->height;
    xcb_xinerama_screen_info_next(&iter);
  }

  free(xqs_reply);

  monitor_create_chain(rects, screens);
}
#endif

xcb_visualid_t get_visual(void) {

  XVisualInfo xv;
  xv.depth = 32;
  int result = 0;
  XVisualInfo *result_ptr = NULL;
  result_ptr = XGetVisualInfo(dpy, VisualDepthMask, &xv, &result);

  if (result > 0) {
    visual_ptr = result_ptr->visual;
    return result_ptr->visualid;
  }

  // Fallback
  visual_ptr = DefaultVisual(dpy, scr_nbr);
  return scr->root_visual;
}

// Parse an X-styled geometry string, we don't support signed offsets though.
bool parse_geometry_string(char *str, int *tmp) {
  char *p = str;
  int i = 0, j;

  if (!str || !str[0])
    return false;

  // The leading = is optional
  if (*p == '=')
    p++;

  while (*p) {
    // A geometry string has only 4 fields
    if (i >= 4) {
      fprintf(stderr, "Invalid geometry specified\n");
      return false;
    }
    // Move on if we encounter a 'x' or '+'
    if (*p == 'x') {
      if (i > 0) // The 'x' must precede '+'
        break;
      i++;
      p++;
      continue;
    }
    if (*p == '+') {
      if (i < 1) // Stray '+', skip the first two fields
        i = 2;
      else
        i++;
      p++;
      continue;
    }
    // A digit must follow
    if (!isdigit(*p)) {
      fprintf(stderr, "Invalid geometry specified\n");
      return false;
    }
    // Try to parse the number
    errno = 0;
    j = strtoul(p, &p, 10);
    if (errno) {
      fprintf(stderr, "Invalid geometry specified\n");
      return false;
    }
    tmp[i] = j;
  }

  return true;
}

void xconn(void) {
  if ((dpy = XOpenDisplay(0)) == NULL) {
    fprintf(stderr, "Couldnt open display\n");
  }

  if ((c = XGetXCBConnection(dpy)) == NULL) {
    fprintf(stderr, "Couldnt connect to X\n");
    exit(EXIT_FAILURE);
  }

  XSetEventQueueOwner(dpy, XCBOwnsEventQueue);

  if (xcb_connection_has_error(c)) {
    fprintf(stderr, "Couldn't connect to X\n");
    exit(EXIT_FAILURE);
  }

  /* Grab infos from the first screen */
  scr = xcb_setup_roots_iterator(xcb_get_setup(c)).data;

  /* Try to get a RGBA visual and build the colormap for that */
  visual = get_visual();
  colormap = xcb_generate_id(c);
  xcb_create_colormap(c, XCB_COLORMAP_ALLOC_NONE, colormap, scr->root, visual);
}

static xcb_get_property_reply_t *lb_get_property(xcb_window_t win,
                                                 xcb_atom_t property,
                                                 xcb_atom_t type) {
  return xcb_get_property_reply(
      c, xcb_get_property(c, 0, win, property, type, 0, 1024), NULL);
}

static void lb_intern_atom(const char *name, xcb_atom_t *atom) {
  xcb_intern_atom_reply_t *rep = xcb_intern_atom_reply(
      c, xcb_intern_atom(c, 0, strlen(name), name), NULL);
  if (rep) {
    *atom = rep->atom;
    free(rep);
  }
}

static bool bar_owns_window(xcb_window_t win) {
  for (monitor_t *mon = monhead; mon; mon = mon->next) {
    if (mon->window == win)
      return true;
  }
  return false;
}

// Lower the bar windows while a fullscreen window is visible on the current
// desktop and raise them again afterwards.  Needed because an override-
// redirect bar (-d) is unmanaged: the WM never restacks it when a window
// goes fullscreen, so it would otherwise stay on top.
void fullscreen_update(void) {
  if (atom_net_client_list == XCB_NONE)
    return;

  bool active = false;
  int32_t cur_desktop = -1;

  if (atom_net_current_desktop != XCB_NONE) {
    xcb_get_property_reply_t *rep =
        lb_get_property(scr->root, atom_net_current_desktop, XCB_ATOM_CARDINAL);
    if (rep) {
      if (rep->format == 32 && rep->value_len >= 1)
        cur_desktop =
            (int32_t) * (const uint32_t *)xcb_get_property_value(rep);
      free(rep);
    }
  }

  xcb_get_property_reply_t *rep =
      lb_get_property(scr->root, atom_net_client_list, XCB_ATOM_WINDOW);
  if (rep) {
    if (rep->format == 32) {
      const xcb_window_t *clients = xcb_get_property_value(rep);
      for (uint32_t i = 0; i < rep->value_len; i++) {
        const xcb_window_t win = clients[i];

        // Watch this window for state changes (unless it is our own bar,
        // where that would replace the event mask we need).
        if (!bar_owns_window(win)) {
          xcb_void_cookie_t cookie = xcb_change_window_attributes_checked(
              c, win, XCB_CW_EVENT_MASK,
              (const uint32_t[]){XCB_EVENT_MASK_PROPERTY_CHANGE});
          free(xcb_request_check(c, cookie)); // window may have vanished
        }

        xcb_get_property_reply_t *srep =
            lb_get_property(win, atom_net_wm_state, XCB_ATOM_ATOM);
        if (!srep)
          continue;
        bool fs = false;
        if (srep->format == 32) {
          const xcb_atom_t *states = xcb_get_property_value(srep);
          for (uint32_t j = 0; j < srep->value_len; j++) {
            if (states[j] == atom_net_wm_state_fullscreen) {
              fs = true;
              break;
            }
          }
        }
        free(srep);
        if (!fs)
          continue;

        // Ignore fullscreen windows on other desktops (sticky ones count).
        if (cur_desktop >= 0 && atom_net_wm_desktop != XCB_NONE) {
          xcb_get_property_reply_t *drep =
              lb_get_property(win, atom_net_wm_desktop, XCB_ATOM_CARDINAL);
          if (drep) {
            if (drep->format == 32 && drep->value_len >= 1) {
              const uint32_t d =
                  *(const uint32_t *)xcb_get_property_value(drep);
              if (d != (uint32_t)cur_desktop && d != 0xFFFFFFFF)
                fs = false;
            }
            free(drep);
          }
        }
        if (fs)
          active = true;
      }
    }
    free(rep);
  }

  if (active != fullscreen_active) {
    fullscreen_active = active;
    const uint32_t mode =
        active ? XCB_STACK_MODE_BELOW : XCB_STACK_MODE_ABOVE;
    for (monitor_t *mon = monhead; mon; mon = mon->next)
      xcb_configure_window(c, mon->window, XCB_CONFIG_WINDOW_STACK_MODE,
                           &mode);
  }
}

void fullscreen_init(void) {
  lb_intern_atom("_NET_CLIENT_LIST", &atom_net_client_list);
  lb_intern_atom("_NET_CURRENT_DESKTOP", &atom_net_current_desktop);
  lb_intern_atom("_NET_WM_DESKTOP", &atom_net_wm_desktop);
  lb_intern_atom("_NET_WM_STATE", &atom_net_wm_state);
  lb_intern_atom("_NET_WM_STATE_FULLSCREEN", &atom_net_wm_state_fullscreen);

  if (atom_net_client_list == XCB_NONE || atom_net_wm_state == XCB_NONE ||
      atom_net_wm_state_fullscreen == XCB_NONE)
    return;

  // Watch for client list and current desktop changes
  xcb_change_window_attributes(
      c, scr->root, XCB_CW_EVENT_MASK,
      (const uint32_t[]){XCB_EVENT_MASK_PROPERTY_CHANGE});

  fullscreen_update();
}

void init(char *wm_name, char *wm_instance) {
  // Try to load a default font
  if (!font_count)
    font_load("fixed");

  // We tried and failed hard, there's something wrong
  if (!font_count)
    exit(EXIT_FAILURE);

  // To make the alignment uniform, find maximum height
  int maxh = font_list[0]->height;
  for (int i = 1; i < font_count; i++)
    maxh = max(maxh, font_list[i]->height);

  // Set maximum height to all fonts
  for (int i = 0; i < font_count; i++)
    font_list[i]->height = maxh;

  // Generate a list of screens
  const xcb_query_extension_reply_t *qe_reply;

  // Initialize monitor list head and tail
  monhead = montail = NULL;

  // Check if RandR is present
  qe_reply = xcb_get_extension_data(c, &xcb_randr_id);

  if (qe_reply && qe_reply->present) {
    get_randr_monitors();
  }
#if WITH_XINERAMA
  else {
    qe_reply = xcb_get_extension_data(c, &xcb_xinerama_id);

    // Check if Xinerama extension is present and active
    if (qe_reply && qe_reply->present) {
      xcb_xinerama_is_active_reply_t *xia_reply;
      xia_reply =
          xcb_xinerama_is_active_reply(c, xcb_xinerama_is_active(c), NULL);

      if (xia_reply && xia_reply->state)
        get_xinerama_monitors();

      free(xia_reply);
    }
  }
#endif

  if (!monhead) {
    // If I fits I sits
    if (bw < 0)
      bw = scr->width_in_pixels - bx;

    // Adjust the height
    if (bh < 0 || bh > scr->height_in_pixels)
      bh = maxh + bu + 2;

    // Check the geometry
    if (bx + bw > scr->width_in_pixels || by + bh > scr->height_in_pixels) {
      fprintf(stderr, "The geometry specified doesn't fit the screen!\n");
      exit(EXIT_FAILURE);
    }

    // If no RandR outputs or Xinerama screens, fall back to using whole screen
    monhead = monitor_new(0, 0, bw, scr->height_in_pixels);
  }

  if (!monhead)
    exit(EXIT_FAILURE);

  // For WM that support EWMH atoms
  set_ewmh_atoms();

  // Create the gc for drawing
  gc[GC_DRAW] = xcb_generate_id(c);
  xcb_create_gc(c, gc[GC_DRAW], monhead->pixmap, XCB_GC_FOREGROUND,
                (const uint32_t[]){fgc.v});

  gc[GC_CLEAR] = xcb_generate_id(c);
  xcb_create_gc(c, gc[GC_CLEAR], monhead->pixmap, XCB_GC_FOREGROUND,
                (const uint32_t[]){bgc.v});

  gc[GC_ATTR] = xcb_generate_id(c);
  xcb_create_gc(c, gc[GC_ATTR], monhead->pixmap, XCB_GC_FOREGROUND,
                (const uint32_t[]){ugc.v});

  // Make the bar visible and clear the pixmap
  for (monitor_t *mon = monhead; mon; mon = mon->next) {
    fill_rect(mon->pixmap, gc[GC_CLEAR], 0, 0, mon->width, bh);
    xcb_map_window(c, mon->window);

    // Make sure that the window really gets in the place it's supposed to be
    // Some WM such as Openbox need this
    xcb_configure_window(c, mon->window,
                         XCB_CONFIG_WINDOW_X | XCB_CONFIG_WINDOW_Y,
                         (const uint32_t[]){mon->x, mon->y});

    // Set the WM_NAME atom to the user specified value
    if (wm_name)
      xcb_change_property(c, XCB_PROP_MODE_REPLACE, mon->window,
                          XCB_ATOM_WM_NAME, XCB_ATOM_STRING, 8, strlen(wm_name),
                          wm_name);

    // set the WM_CLASS atom instance to the executable name
    if (wm_instance) {
      char *wm_class;
      int wm_class_offset, wm_class_len;

      // WM_CLASS is nullbyte seperated: wm_instance + "\0Bar\0"
      wm_class_offset = strlen(wm_instance) + 1;
      wm_class_len = wm_class_offset + 4;

      wm_class = calloc(1, wm_class_len + 1);
      strcpy(wm_class, wm_instance);
      strcpy(wm_class + wm_class_offset, "Bar");

      xcb_change_property(c, XCB_PROP_MODE_REPLACE, mon->window,
                          XCB_ATOM_WM_CLASS, XCB_ATOM_STRING, 8, wm_class_len,
                          wm_class);

      free(wm_class);
    }
  }

  char color[] = "#ffffff";
  uint32_t nfgc = fgc.v & 0x00ffffff;
  snprintf(color, sizeof(color), "#%06X", nfgc);

  if (!XftColorAllocName(dpy, visual_ptr, colormap, color, &sel_fg)) {
    fprintf(stderr, "Couldn't allocate xft font color '%s'\n", color);
  }

  fullscreen_init();
  xcb_flush(c);
}

void cleanup(void) {
  free(area_stack.area);
  for (int i = 0; i < font_count; i++) {
    if (font_list[i]->xft_ft) {
      XftFontClose(dpy, font_list[i]->xft_ft);
    } else {
      xcb_close_font(c, font_list[i]->ptr);
      free(font_list[i]->width_lut);
    }
    free(font_list[i]);
  }
  free(font_list);

  while (monhead) {
    monitor_t *next = monhead->next;
    xcb_destroy_window(c, monhead->window);
    xcb_free_pixmap(c, monhead->pixmap);
    free(monhead->name);
    free(monhead);
    monhead = next;
  }

  XftColorFree(dpy, visual_ptr, colormap, &sel_fg);

  if (gc[GC_DRAW])
    xcb_free_gc(c, gc[GC_DRAW]);
  if (gc[GC_CLEAR])
    xcb_free_gc(c, gc[GC_CLEAR]);
  if (gc[GC_ATTR])
    xcb_free_gc(c, gc[GC_ATTR]);
  if (c)
    xcb_disconnect(c);
}

char *strip_path(char *path) {
  char *slash;

  if (path == NULL || *path == '\0')
    return strdup("lemonbar");

  slash = strrchr(path, '/');
  if (slash != NULL)
    return strndup(slash + 1, 31);

  return strndup(path, 31);
}

void sighandle(int signal) {
  if (signal == SIGINT || signal == SIGTERM)
    exit(EXIT_SUCCESS);
}

int main(int argc, char **argv) {
  struct pollfd pollin[2] = {
      {.fd = STDIN_FILENO, .events = POLLIN},
      {.fd = -1, .events = POLLIN},
  };
  xcb_generic_event_t *ev;
  xcb_expose_event_t *expose_ev;
  xcb_button_press_event_t *press_ev;
  xcb_render_pictforminfo_t *fmt;
  xcb_render_pictformat_t fmtid;
  const xcb_render_query_pict_formats_reply_t *fmt_rep;
  char input[4096] = {
      0,
  };
  size_t input_offset = 0;
  bool permanent = false;
  int geom_v[4] = {-1, -1, 0, 0};
  int ch, areas;
  char *wm_name;
  char *instance_name;

  // Install the parachute!
  atexit(cleanup);
  signal(SIGINT, sighandle);
  signal(SIGTERM, sighandle);

  // B/W combo
  dbgc = bgc = (rgba_t)0x00000000U;
  dfgc = fgc = (rgba_t)0xffffffffU;

  dugc = ugc = fgc;

  // A safe default
  areas = 10;
  wm_name = NULL;

  instance_name = strip_path(argv[0]);

  // Connect to the Xserver and initialize scr
  xconn();

  while ((ch = getopt(argc, argv, "hg:brRdf:a:pu:B:F:U:n:o:")) != -1) {
    switch (ch) {
    case 'h':
      printf(
          "lemonbar version %s patched with XFT support and vertical transform "
          "support \n",
          VERSION);
      printf("usage: %s [-h | -r | -R | -g | -b | -d | -f | -a | -p | -n | -u "
             "| -B | -F]\n"
             "\t-h Show this help\n"
             "\t-g Set the bar geometry {width}x{height}+{xoffset}+{yoffset}\n"
             "\t-b Put the bar at the bottom of the screen\n"
             "\t-d Force docking (use this if your WM isn't EWMH compliant)\n"
             "\t-f Set the font name to use\n"
             "\t-a Number of clickable areas available (default is 10)\n"
             "\t-p Don't close after the data ends\n"
             "\t-n Set the WM_NAME atom to the specified value for this bar\n"
             "\t-u Set the underline/overline height in pixels\n"
             "\t-r Rotate text 90deg to the right\n"
             "\t-R Rotate text 90deg to the left\n"
             "\t-B Set background color in #AARRGGBB\n"
             "\t-F Set foreground color in #AARRGGBB\n"
             "\t-o Add a vertical offset to the text, it can be negative\n",
             argv[0]);
      exit(EXIT_SUCCESS);
    case 'g':
      (void)parse_geometry_string(optarg, geom_v);
      break;
    case 'p':
      permanent = true;
      break;
    case 'n':
      wm_name = strdup(optarg);
      break;
    case 'R':
      rotate_text = 2;
      break;
    case 'r':
      rotate_text = 1;
      break;
    case 'b':
      topbar = false;
      break;
    case 'd':
      dock = true;
      break;
    case 'f':
      font_load(optarg);
      break;
    case 'u':
      bu = strtoul(optarg, NULL, 10);
      break;
    case 'o':
      add_y_offset(strtol(optarg, NULL, 10));
      break;
    case 'B':
      dbgc = bgc = parse_color(optarg, NULL, (rgba_t)0x00000000U);
      break;
    case 'F':
      dfgc = fgc = parse_color(optarg, NULL, (rgba_t)0xffffffffU);
      break;
    case 'U':
      dugc = ugc = parse_color(optarg, NULL, fgc);
      break;
    case 'a':
      areas = strtoul(optarg, NULL, 10);
      break;
    }
  }

  // Initialize the stack holding the clickable areas
  area_stack.at = 0;
  area_stack.max = areas;
  if (areas) {
    area_stack.area = calloc(areas, sizeof(area_t));

    if (!area_stack.area) {
      fprintf(stderr,
              "Could not allocate enough memory for %d clickable areas, try "
              "lowering the number\n",
              areas);
      return EXIT_FAILURE;
    }
  } else
    area_stack.area = NULL;

  // Copy the geometry values in place
  bw = geom_v[0];
  bh = geom_v[1];
  bx = geom_v[2];
  by = geom_v[3];

  // Do the heavy lifting
  init(wm_name, instance_name);
  // The string is strdup'd when the command line arguments are parsed
  free(wm_name);
  // The string is strdup'd when stripping argv[0]
  free(instance_name);
  // Get the fd to Xserver
  pollin[1].fd = xcb_get_file_descriptor(c);

#ifdef __OpenBSD__
  if (pledge("stdio rpath", NULL) < 0) {
    err(EXIT_FAILURE, "pledge failed");
  }
#endif

  fmt_rep = xcb_render_util_query_formats(c);
  fmt =
      xcb_render_util_find_standard_format(fmt_rep, XCB_PICT_STANDARD_ARGB_32);
  fmtid = fmt->id;
  xcb_render_util_disconnect(c);

  for (;;) {
    bool redraw = false;

    // If connection is in error state, then it has been shut down.
    if (xcb_connection_has_error(c))
      break;

    int pr = poll(pollin, 2, -1);
    if (pr > 0) {
      if (pollin[0].revents & POLLHUP) { // No more data...
        if (permanent)
          pollin[0].fd = -1; // ...null the fd and continue polling :D
        else
          break; // ...bail out
      }
      if (pollin[0].revents & POLLIN) { // New input, process it
        while (true) {
          ssize_t r = read(STDIN_FILENO, input + input_offset,
                           sizeof(input) - input_offset);
          if (r == 0)
            break; // EOF
          if (r < 0) {
            if (errno == EINTR)
              continue;
            exit(EXIT_FAILURE);
          }

          input_offset += r;

          // Try to find the last complete input line in the buffer.
          char *input_end = input + input_offset;
          char *last_nl = memrchr(input, '\n', input_end - input);

          if (last_nl) {
            char *prev_nl =
                (last_nl != input) ? memrchr(input, '\n', last_nl - 1 - input)
                                   : NULL;
            char *begin = prev_nl ? prev_nl + 1 : input;

            *last_nl = '\0';

            parse(begin);
            redraw = true;

            // Move the unparsed part back to the beginning.
            const size_t remaining = input_end - (last_nl + 1);
            if (remaining != 0)
              memmove(input, last_nl + 1, remaining);
            input_offset = remaining;

            break;
          }

          // The input buffer is full and we haven't seen a newline
          // yet, discard everything and start from zero.
          if (sizeof(input) == input_offset)
            input_offset = 0;
        }
      }
    }

    // Always drain X events: synchronous XCB replies during rendering can
    // read events into XCB's internal queue, leaving poll() with no POLLIN.
    while ((ev = xcb_poll_for_event(c))) {
      expose_ev = (xcb_expose_event_t *)ev;

      switch (ev->response_type & 0x7F) {
      case XCB_EXPOSE:
        if (expose_ev->count == 0)
          redraw = true;
        break;
      case XCB_PROPERTY_NOTIFY: {
        xcb_property_notify_event_t *prop_ev =
            (xcb_property_notify_event_t *)ev;
        if (prop_ev->window == scr->root) {
          if (prop_ev->atom == atom_net_client_list ||
              prop_ev->atom == atom_net_current_desktop)
            fullscreen_update();
        } else if (prop_ev->atom == atom_net_wm_state) {
          fullscreen_update();
        }
        break;
      }
      case XCB_BUTTON_PRESS:
        press_ev = (xcb_button_press_event_t *)ev;
        {
          area_t *area = NULL;
          if (rotate_text == 0) {
            area = area_get(press_ev->event, press_ev->detail,
                            press_ev->event_x);
          } else if (rotate_text == 1) {
            area = area_get(press_ev->event, press_ev->detail,
                            press_ev->event_y);
          } else if (rotate_text == 2) {
            area = area_get(press_ev->event, press_ev->detail,
                            monhead->width - press_ev->event_y);
          }

          // Respond to the click
          if (area) {
            (void)write(STDOUT_FILENO, area->cmd, strlen(area->cmd));
            (void)write(STDOUT_FILENO, "\n", 1);
          }
        }
        break;
      }

      free(ev);
    }

    if (redraw) { // Copy our temporary pixmap onto the window
      for (monitor_t *mon = monhead; mon; mon = mon->next) {
        if (rotate_text != 0) {
          xcb_pixmap_t rotate_pmap = xcb_generate_id(c);
          // reverse width and height
          xcb_create_pixmap(c, mon->depth, rotate_pmap, mon->window, bh,
                            mon->width);
          xcb_change_gc(c, gc[GC_DRAW], XCB_GC_FOREGROUND,
                        (const uint32_t[]){fgc.v});
          xcb_poly_fill_rectangle(
              c, rotate_pmap, gc[GC_DRAW], 1,
              (const xcb_rectangle_t[]){{0, 0, bh, mon->width}});
          rotate_pixmap(c, mon->pixmap, rotate_pmap, fmtid);
          xcb_copy_area(c, rotate_pmap, mon->window, gc[GC_DRAW], 0, 0, 0, 0,
                        bh, mon->width);
          xcb_free_pixmap(c, rotate_pmap);
        } else {
          xcb_copy_area(c, mon->pixmap, mon->window, gc[GC_DRAW], 0, 0, 0, 0,
                        mon->width, bh);
        }
      }
    }

    xcb_flush(c);
  }

  return EXIT_SUCCESS;
}
