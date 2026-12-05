/* Copyright 2026 Google LLC */
/* Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License. */
/*
 * Tiny, trivially auditable ZERO-FLOAT C/GMP accelerator for exact_q9._run_bnb
 * on the pure-integer (not has_rad) path: Bernstein coefficients aa + optional
 * bilinear Lorenz hinges only (NO radicals, NO sqrtlo, NO Fraction logic).
 *
 * Bit-for-bit identical to pure-Python exact_q9.py (same DFS stack order, hinge
 * classification, positivity check, exact integer corner falsification, branching
 * axis rule, exact integer de Casteljau splitting, node counts, and depths).
 *
 * Compiled on demand from Python with:
 *   gcc -O3 -shared -fPIC bnb_gmp.c -o <out.so> <libgmp.so.10>
 * Declares GMP's frozen LP64 ABI (__mpz_struct and __gmpz_*) inline (no gmp.h).
 */

#include <limits.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned long mp_limb_t;
typedef struct {
    int _mp_alloc;
    int _mp_size;
    mp_limb_t *_mp_d;
} __mpz_struct;
typedef __mpz_struct mpz_t[1];
typedef __mpz_struct *mpz_ptr;
typedef const __mpz_struct *mpz_srcptr;

_Static_assert(sizeof(mp_limb_t) == sizeof(unsigned long), "mp_limb_t must match unsigned long");
_Static_assert(sizeof(int) == 4, "GMP __mpz_struct _mp_alloc/_mp_size assume 32-bit int");
_Static_assert(offsetof(__mpz_struct, _mp_size) == sizeof(int), "__mpz_struct layout mismatch");
_Static_assert(sizeof(uint64_t) == 8, "uint64_t must be 64-bit");

extern const int __gmp_bits_per_limb;

extern void __gmpz_init(mpz_ptr);
extern void __gmpz_clear(mpz_ptr);
extern void __gmpz_set(mpz_ptr, mpz_srcptr);
extern void __gmpz_set_ui(mpz_ptr, unsigned long);
extern int  __gmpz_set_str(mpz_ptr, const char *, int);
extern void __gmpz_add(mpz_ptr, mpz_srcptr, mpz_srcptr);
extern void __gmpz_sub(mpz_ptr, mpz_srcptr, mpz_srcptr);
extern void __gmpz_mul(mpz_ptr, mpz_srcptr, mpz_srcptr);
extern void __gmpz_mul_ui(mpz_ptr, mpz_srcptr, unsigned long);
extern void __gmpz_addmul(mpz_ptr, mpz_srcptr, mpz_srcptr);
extern void __gmpz_addmul_ui(mpz_ptr, mpz_srcptr, unsigned long);
extern void __gmpz_mul_2exp(mpz_ptr, mpz_srcptr, unsigned long);
extern void __gmpz_tdiv_q(mpz_ptr, mpz_srcptr, mpz_srcptr);
extern int  __gmpz_cmp(mpz_srcptr, mpz_srcptr);
extern int  __gmpz_cmp_si(mpz_srcptr, long);
extern void __gmpz_abs(mpz_ptr, mpz_srcptr);

static inline int mpz_sgn_i(mpz_srcptr x) {
    return x->_mp_size < 0 ? -1 : (x->_mp_size > 0 ? 1 : 0);
}

static int parse_hex(char **cur, mpz_ptr out) {
    char *p = *cur;
    while (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r') p++;
    if (*p == '\0') return -1;
    char *s = p;
    while (*p && *p != ' ' && *p != '\t' && *p != '\n' && *p != '\r') p++;
    char sv = *p;
    *p = '\0';
    int rc = __gmpz_set_str(out, s, 16);
    *p = sv;
    *cur = p;
    return rc == 0 ? 0 : -1;
}

/* Exact integer de Casteljau bisection on (nt, nb, ny) along ax in {0, 1, 2}. */
static void split_3d(const mpz_t *a, mpz_t *L, mpz_t *R, int nt, int nb, int ny, int ax, mpz_t *v) {
    int N = nt * nb * ny;
    int len = (ax == 0) ? nt : (ax == 1 ? nb : ny);
    int stride = (ax == 0) ? (nb * ny) : (ax == 1 ? ny : 1);
    int chunk = stride * len;
    int n = len - 1;
    for (int st = 0; st < N; st += chunk) {
        for (int off = 0; off < stride; off++) {
            int s0 = st + off;
            for (int i = 0; i < len; i++) __gmpz_set(v[i], a[s0 + i * stride]);
            __gmpz_mul_2exp(L[s0], v[0], (unsigned long)n);
            __gmpz_mul_2exp(R[s0 + n * stride], v[n], (unsigned long)n);
            for (int k = 1; k < len; k++) {
                int lim = len - k;
                for (int i = 0; i < lim; i++) __gmpz_add(v[i], v[i], v[i + 1]);
                unsigned long sh = (unsigned long)(n - k);
                __gmpz_mul_2exp(L[s0 + k * stride], v[0], sh);
                __gmpz_mul_2exp(R[s0 + (n - k) * stride], v[lim - 1], sh);
            }
        }
    }
}

typedef struct {
    mpz_t *aa;          /* N = nt * nb * ny_cur */
    mpz_t *hng;         /* n_hng * 5: (w_i, v0, v1, v2, v3) */
    int n_hng;
    uint64_t bx_idx[3];
    int bx_bits[3];
    int dep;
} Node;

static int node_alloc(Node *nd, int N, int n_hng) {
    memset(nd, 0, sizeof(*nd));
    if (N <= 0 || n_hng < 0 || n_hng > INT_MAX / 5) return -1;
    nd->n_hng = n_hng;
    nd->aa = (mpz_t *)malloc((size_t)N * sizeof(mpz_t));
    if (!nd->aa) return -1;
    for (int i = 0; i < N; i++) __gmpz_init(nd->aa[i]);
    if (n_hng > 0) {
        size_t n_slots = (size_t)n_hng * 5U;
        nd->hng = (mpz_t *)malloc(n_slots * sizeof(mpz_t));
        if (!nd->hng) return -1;
        for (size_t i = 0; i < n_slots; i++) __gmpz_init(nd->hng[i]);
    }
    return 0;
}

static void node_free(Node *nd, int N) {
    if (nd->aa) { for (int i = 0; i < N; i++) __gmpz_clear(nd->aa[i]); free(nd->aa); nd->aa = NULL; }
    if (nd->hng) { for (int i = 0; i < nd->n_hng * 5; i++) __gmpz_clear(nd->hng[i]); free(nd->hng); nd->hng = NULL; }
}

typedef struct {
    int status;         /* 1=pass, 0=negative vertex, 2=subdivision limit, -1=error */
    int nodes;
    int depth;
    uint64_t bx_idx[3];
    int bx_bits[3];
    int fail_corner[3]; /* (it_c>0, ib_c>0, iy>0) on status==0 */
} BnbResult;

/* Startup GMP ABI + arithmetic self-test (returns 0 on pass, nonzero on ABI/math mismatch). */
int bnb_gmp_abi_selftest(void) {
    if (__gmp_bits_per_limb != (int)(sizeof(mp_limb_t) * CHAR_BIT)) return -1;
    mpz_t a, b, c, d, q;
    __gmpz_init(a); __gmpz_init(b); __gmpz_init(c); __gmpz_init(d); __gmpz_init(q);
    int ok = 1;
    /* 160-bit exact carry, signed shift, full-width ulong, and positive tdiv_q check */
    if (__gmpz_set_str(a, "123456789abcdef0123456789abcdef012345678", 16) != 0) ok = 0;
    if (__gmpz_set_str(b, "-fedcba9876543210fedcba9876543210fedcba98", 16) != 0) ok = 0;
    __gmpz_mul_2exp(c, b, 8UL);                       /* (-b_abs) << 8 must stay negative */
    if (mpz_sgn_i(c) >= 0 || __gmpz_cmp_si(c, 0L) >= 0) ok = 0;
    __gmpz_add(d, a, b);                              /* negative sum */
    __gmpz_abs(d, d);
    __gmpz_sub(d, d, a);
    __gmpz_add(d, d, b);                              /* |a+b| - a + b == -2a */
    __gmpz_mul_2exp(q, a, 1UL);
    __gmpz_add(d, d, q);                              /* must be exactly 0 */
    if (mpz_sgn_i(d) != 0 || __gmpz_cmp_si(d, 0L) != 0) ok = 0;
    /* Full-width unsigned long check (detects ILP32/LP64 limb-width mismatch) */
    unsigned long hi_bit = 1UL << (sizeof(unsigned long) * CHAR_BIT - 1U);
    __gmpz_set_ui(a, hi_bit);
    __gmpz_mul_2exp(b, a, 1UL);
    __gmpz_set_ui(c, 1UL);
    __gmpz_mul_2exp(d, c, (unsigned long)(sizeof(unsigned long) * CHAR_BIT));
    if (__gmpz_cmp(b, d) != 0) ok = 0;
    __gmpz_set_ui(a, 777UL); __gmpz_set_ui(b, 100UL);
    __gmpz_mul_2exp(c, a, 8UL);
    __gmpz_tdiv_q(q, c, b);                           /* (777 << 8) // 100 == 1989 */
    if (__gmpz_cmp_si(q, 1989L) != 0) ok = 0;
    __gmpz_clear(a); __gmpz_clear(b); __gmpz_clear(c); __gmpz_clear(d); __gmpz_clear(q);
    return ok ? 0 : -1;
}

int bnb_q9_norad_run(
    int nt, int nb, int ny_cur, int n_hng_init,
    const int *axes_cur, int n_ax_cur,
    int maxn, int maxd,
    const char *hex_buf,
    BnbResult *out
) {
    if (!out || !hex_buf || nt < 1 || nb < 1 || ny_cur < 1 || n_hng_init < 0
        || n_ax_cur < 0 || (n_ax_cur > 0 && !axes_cur)
        || maxn < 1 || maxd < 0 || maxd > 63
        || (n_hng_init > 0 && (nt < 2 || nb < 2))) {
        if (out) out->status = -1;
        return -1;
    }
    const int shp_chk[3] = {nt, nb, ny_cur};
    for (int i = 0; i < n_ax_cur; i++) {
        int ax = axes_cur[i];
        if (ax < 0 || ax > 2 || shp_chk[ax] < 2) {
            out->status = -1;
            return -1;
        }
    }
    memset(out, 0, sizeof(*out));
    out->status = -1;

    if ((size_t)nt > (size_t)INT_MAX / (size_t)nb) return -1;
    int ntb = nt * nb;
    if ((size_t)ntb > (size_t)INT_MAX / (size_t)ny_cur) return -1;
    int N = ntb * ny_cur;
    if ((size_t)ntb > (size_t)INT_MAX / 4U) return -1;
    if (n_hng_init > INT_MAX / 5) return -1;

    int dt = nt - 1, db = nb - 1, dy_cur = ny_cur - 1;
    unsigned long dtdb = (unsigned long)dt * (unsigned long)db;
    int max_dim = nt > nb ? nt : nb;
    if (ny_cur > max_dim) max_dim = ny_cur;

    size_t hex_len = strlen(hex_buf);
    char *buf = (char *)malloc(hex_len + 1U);
    unsigned long *ew = (unsigned long *)malloc((size_t)ntb * 4U * sizeof(unsigned long));
    int stack_cap = maxd + 16 < 32 ? 32 : maxd + 16;
    Node *stack = (Node *)calloc((size_t)stack_cap, sizeof(Node));
    mpz_t *v_scr = (mpz_t *)malloc((size_t)max_dim * sizeof(mpz_t));
    int *keep = n_hng_init > 0 ? (int *)malloc((size_t)n_hng_init * sizeof(int)) : NULL;
    int sp = 0;

    mpz_t F0, F1, F2, F3, H0, H1, H2, H3, ht, hb, delta, hj, l_add, an, wa, t1, t2, m0, m1;
    mpz_ptr T[] = {F0,F1,F2,F3,H0,H1,H2,H3,ht,hb,delta,hj,l_add,an,wa,t1,t2,m0,m1};
    int nT = (int)(sizeof(T) / sizeof(T[0]));
    for (int i = 0; i < nT; i++) __gmpz_init(T[i]);
    if (v_scr) for (int i = 0; i < max_dim; i++) __gmpz_init(v_scr[i]);

    if (!buf || !ew || !stack || !v_scr || (n_hng_init > 0 && !keep)) goto cleanup;
    memcpy(buf, hex_buf, hex_len + 1U);
    char *cur = buf;

    for (int it = 0; it < nt; it++) {
        for (int ib = 0; ib < nb; ib++) {
            size_t j = ((size_t)it * (size_t)nb + (size_t)ib) * 4U;
            ew[j + 0U] = (unsigned long)(dt - it) * (unsigned long)(db - ib);
            ew[j + 1U] = (unsigned long)(dt - it) * (unsigned long)ib;
            ew[j + 2U] = (unsigned long)it * (unsigned long)(db - ib);
            ew[j + 3U] = (unsigned long)it * (unsigned long)ib;
        }
    }

    if (node_alloc(&stack[0], N, n_hng_init) != 0) { node_free(&stack[0], N); goto cleanup; }
    sp = 1;
    for (int i = 0; i < N; i++) if (parse_hex(&cur, stack[0].aa[i]) != 0) goto cleanup;
    for (int i = 0; i < n_hng_init * 5; i++) if (parse_hex(&cur, stack[0].hng[i]) != 0) goto cleanup;
    while (*cur == ' ' || *cur == '\t' || *cur == '\n' || *cur == '\r') cur++;
    if (*cur != '\0') goto cleanup;

    const int cit[4] = {0, 0, dt, dt}, cib[4] = {0, db, 0, db};
    const int iyc[2] = {0, dy_cur}, n_iyc = (dy_cur == 0) ? 1 : 2;
    const int shp[3] = {nt, nb, ny_cur};
    int nodes = 0, deep = 0;

    while (sp > 0) {
        Node nd = stack[--sp];
        nodes++;
        int dep = nd.dep, n_keep = 0;

        /* 1) Classify Lorenz hinges: drop hi<=0, fold lo>=0 into aa, bound crossing hinges */
        __gmpz_set_ui(F0, 0); __gmpz_set_ui(F1, 0); __gmpz_set_ui(F2, 0); __gmpz_set_ui(F3, 0);
        __gmpz_set_ui(H0, 0); __gmpz_set_ui(H1, 0); __gmpz_set_ui(H2, 0); __gmpz_set_ui(H3, 0);
        __gmpz_set_ui(ht, 0); __gmpz_set_ui(hb, 0);
        for (int hi = 0; hi < nd.n_hng; hi++) {
            mpz_ptr wi = nd.hng[hi*5], v0 = nd.hng[hi*5+1], v1 = nd.hng[hi*5+2], v2 = nd.hng[hi*5+3], v3 = nd.hng[hi*5+4];
            mpz_srcptr lo = (__gmpz_cmp(v0, v1) < 0) ? v0 : v1;
            if (__gmpz_cmp(v2, lo) < 0) lo = v2;
            if (__gmpz_cmp(v3, lo) < 0) lo = v3;
            mpz_srcptr h_ = (__gmpz_cmp(v0, v1) > 0) ? v0 : v1;
            if (__gmpz_cmp(v2, h_) > 0) h_ = v2;
            if (__gmpz_cmp(v3, h_) > 0) h_ = v3;
            if (mpz_sgn_i(h_) <= 0) continue;
            if (mpz_sgn_i(lo) >= 0) {
                __gmpz_addmul(F0, wi, v0); __gmpz_addmul(F1, wi, v1);
                __gmpz_addmul(F2, wi, v2); __gmpz_addmul(F3, wi, v3);
                continue;
            }
            keep[n_keep++] = hi;
            __gmpz_mul_2exp(t1, h_, 8UL);
            __gmpz_sub(t2, h_, lo);
            __gmpz_tdiv_q(an, t1, t2);
            __gmpz_mul(wa, wi, an);
            __gmpz_addmul(H0, wa, v0); __gmpz_addmul(H1, wa, v1);
            __gmpz_addmul(H2, wa, v2); __gmpz_addmul(H3, wa, v3);
            __gmpz_sub(t1, v2, v0); __gmpz_abs(t1, t1);
            __gmpz_sub(t2, v3, v1); __gmpz_abs(t2, t2);
            __gmpz_add(t1, t1, t2); __gmpz_addmul(ht, wi, t1);
            __gmpz_sub(t1, v1, v0); __gmpz_abs(t1, t1);
            __gmpz_sub(t2, v3, v2); __gmpz_abs(t2, t2);
            __gmpz_add(t1, t1, t2); __gmpz_addmul(hb, wi, t1);
        }
        if (mpz_sgn_i(F0) || mpz_sgn_i(F1) || mpz_sgn_i(F2) || mpz_sgn_i(F3)) {
            for (int j = 0; j < ntb; j++) {
                __gmpz_mul_ui(delta, F0, ew[j*4]);
                __gmpz_addmul_ui(delta, F1, ew[j*4+1]);
                __gmpz_addmul_ui(delta, F2, ew[j*4+2]);
                __gmpz_addmul_ui(delta, F3, ew[j*4+3]);
                if (mpz_sgn_i(delta) != 0) {
                    int base = j * ny_cur;
                    for (int k = base; k < base + ny_cur; k++) __gmpz_add(nd.aa[k], nd.aa[k], delta);
                }
            }
        }

        /* 2) Pure-integer positivity check */
        int hinge_only_fail = 0, all_ok = 1;
        if (n_keep == 0) {
            for (int i = 0; i < N; i++) if (mpz_sgn_i(nd.aa[i]) < 0) { all_ok = 0; break; }
        } else {
            for (int j = 0; j < ntb; j++) {
                __gmpz_mul_ui(hj, H0, ew[j*4]);
                __gmpz_addmul_ui(hj, H1, ew[j*4+1]);
                __gmpz_addmul_ui(hj, H2, ew[j*4+2]);
                __gmpz_addmul_ui(hj, H3, ew[j*4+3]);
                int base = j * ny_cur;
                mpz_srcptr mp = nd.aa[base];
                for (int k = base + 1; k < base + ny_cur; k++) if (__gmpz_cmp(nd.aa[k], mp) < 0) mp = nd.aa[k];
                __gmpz_mul_2exp(t1, mp, 8UL);
                __gmpz_add(t1, t1, hj);
                if (mpz_sgn_i(t1) < 0) { hinge_only_fail = (mpz_sgn_i(mp) >= 0); all_ok = 0; break; }
            }
        }
        if (all_ok) { if (dep > deep) deep = dep; node_free(&nd, N); continue; }

        /* 3) Exact integer corner falsification check */
        for (int c = 0; c < 4; c++) {
            int jj = (cit[c] * nb + cib[c]) * ny_cur;
            __gmpz_set_ui(l_add, 0);
            for (int ki = 0; ki < n_keep; ki++) {
                mpz_srcptr vc = nd.hng[keep[ki]*5 + 1 + c];
                if (mpz_sgn_i(vc) > 0) __gmpz_addmul(l_add, nd.hng[keep[ki]*5], vc);
            }
            __gmpz_mul_ui(l_add, l_add, dtdb);
            for (int k = 0; k < n_iyc; k++) {
                __gmpz_add(t1, nd.aa[jj + iyc[k]], l_add);
                if (mpz_sgn_i(t1) < 0) {
                    out->status = 0; out->nodes = nodes; out->depth = dep;
                    for (int a = 0; a < 3; a++) { out->bx_idx[a] = nd.bx_idx[a]; out->bx_bits[a] = nd.bx_bits[a]; }
                    out->fail_corner[0] = cit[c] > 0; out->fail_corner[1] = cib[c] > 0; out->fail_corner[2] = iyc[k] > 0;
                    node_free(&nd, N); goto done;
                }
            }
        }

        /* 4) Subdivision limit & axis selection */
        if (dep >= maxd || nodes >= maxn || n_ax_cur == 0) {
            out->status = 2; out->nodes = nodes; out->depth = dep;
            for (int a = 0; a < 3; a++) { out->bx_idx[a] = nd.bx_idx[a]; out->bx_bits[a] = nd.bx_bits[a]; }
            node_free(&nd, N); goto done;
        }
        int ax;
        if (hinge_only_fail && n_keep > 0 && (dep & 3) != 3) {
            int cmp = __gmpz_cmp(ht, hb);
            if (cmp > 0 && nt > 1) ax = 0;
            else if (cmp < 0 && nb > 1) ax = 1;
            else if (nt > 1 && nb > 1) ax = ((dep & 1) == 0) ? 0 : 1;
            else ax = axes_cur[dep % n_ax_cur];
        } else {
            ax = axes_cur[dep % n_ax_cur];
        }
        unsigned long pw = (unsigned long)(shp[ax] - 1);

        if (sp + 2 > stack_cap) {
            if (stack_cap > INT_MAX / 2) { node_free(&nd, N); goto cleanup; }
            Node *ns = (Node *)realloc(stack, (size_t)stack_cap * 2U * sizeof(Node));
            if (!ns) { node_free(&nd, N); goto cleanup; }
            stack = ns; stack_cap *= 2;
        }
        Node ch_l, ch_r;
        if (node_alloc(&ch_l, N, n_keep) != 0) { node_free(&ch_l, N); node_free(&nd, N); goto cleanup; }
        if (node_alloc(&ch_r, N, n_keep) != 0) { node_free(&ch_l, N); node_free(&ch_r, N); node_free(&nd, N); goto cleanup; }

        split_3d(nd.aa, ch_l.aa, ch_r.aa, nt, nb, ny_cur, ax, v_scr);
        for (int ki = 0; ki < n_keep; ki++) {
            int hi = keep[ki];
            mpz_srcptr wi = nd.hng[hi*5], v0 = nd.hng[hi*5+1], v1 = nd.hng[hi*5+2], v2 = nd.hng[hi*5+3], v3 = nd.hng[hi*5+4];
            __gmpz_set(ch_l.hng[ki*5], wi); __gmpz_set(ch_r.hng[ki*5], wi);
            if (ax == 2) {
                for (int c = 1; c <= 4; c++) {
                    __gmpz_mul_2exp(ch_l.hng[ki*5+c], nd.hng[hi*5+c], pw);
                    __gmpz_set(ch_r.hng[ki*5+c], ch_l.hng[ki*5+c]);
                }
            } else if (ax == 0) {
                __gmpz_add(t1, v0, v2); __gmpz_mul_2exp(m0, t1, pw - 1UL);
                __gmpz_add(t1, v1, v3); __gmpz_mul_2exp(m1, t1, pw - 1UL);
                __gmpz_mul_2exp(ch_l.hng[ki*5+1], v0, pw); __gmpz_mul_2exp(ch_l.hng[ki*5+2], v1, pw);
                __gmpz_set(ch_l.hng[ki*5+3], m0); __gmpz_set(ch_l.hng[ki*5+4], m1);
                __gmpz_set(ch_r.hng[ki*5+1], m0); __gmpz_set(ch_r.hng[ki*5+2], m1);
                __gmpz_mul_2exp(ch_r.hng[ki*5+3], v2, pw); __gmpz_mul_2exp(ch_r.hng[ki*5+4], v3, pw);
            } else {
                __gmpz_add(t1, v0, v1); __gmpz_mul_2exp(m0, t1, pw - 1UL);
                __gmpz_add(t1, v2, v3); __gmpz_mul_2exp(m1, t1, pw - 1UL);
                __gmpz_mul_2exp(ch_l.hng[ki*5+1], v0, pw); __gmpz_set(ch_l.hng[ki*5+2], m0);
                __gmpz_mul_2exp(ch_l.hng[ki*5+3], v2, pw); __gmpz_set(ch_l.hng[ki*5+4], m1);
                __gmpz_set(ch_r.hng[ki*5+1], m0); __gmpz_mul_2exp(ch_r.hng[ki*5+2], v1, pw);
                __gmpz_set(ch_r.hng[ki*5+3], m1); __gmpz_mul_2exp(ch_r.hng[ki*5+4], v3, pw);
            }
        }
        for (int a = 0; a < 3; a++) {
            ch_l.bx_idx[a] = ch_r.bx_idx[a] = nd.bx_idx[a];
            ch_l.bx_bits[a] = ch_r.bx_bits[a] = nd.bx_bits[a];
        }
        ch_l.bx_idx[ax] = nd.bx_idx[ax] << 1;          ch_l.bx_bits[ax] = nd.bx_bits[ax] + 1;
        ch_r.bx_idx[ax] = (nd.bx_idx[ax] << 1) | 1ULL; ch_r.bx_bits[ax] = nd.bx_bits[ax] + 1;
        ch_l.dep = ch_r.dep = dep + 1;
        node_free(&nd, N);
        stack[sp++] = ch_l;
        stack[sp++] = ch_r;
    }
    out->status = 1; out->nodes = nodes; out->depth = deep;

done:
cleanup:
    for (int i = 0; i < sp; i++) node_free(&stack[i], N);
    free(stack);
    for (int i = 0; i < nT; i++) __gmpz_clear(T[i]);
    if (v_scr) { for (int i = 0; i < max_dim; i++) __gmpz_clear(v_scr[i]); free(v_scr); }
    free(keep); free(ew); free(buf);
    return (out->status >= 0) ? 0 : -1;
}
