/*
 * BonsaiX (PID = 0x61) Standalone C11 Reference Implementation & KAT Generator
 * Suite: BonsaiX-BLAKE2-q2e28-160-w4c-f16a10-t5-8-8-16
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define PID         0x61u
#define N_BYTES     20u
#define K_BYTES     32u
#define PK_BYTES    40u
#define SIG_BYTES   9088u
#define K_FORS      16u
#define A_FORS      10u
#define T_FORS      1024u
#define L_WOTS      80u
#define SIGMA_WOTS  92u
#define H0          8u
#define H1          8u
#define H2          16u

static inline uint32_t load32le(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static inline uint64_t load64le(const uint8_t *p) {
    return (uint64_t)load32le(p) | ((uint64_t)load32le(p + 4) << 32);
}
static inline void store32le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}
static inline void store64le(uint8_t *p, uint64_t v) {
    store32le(p, (uint32_t)v); store32le(p + 4, (uint32_t)(v >> 32));
}
static inline uint32_t rotr32(uint32_t x, unsigned n) { return (x >> n) | (x << (32 - n)); }
static inline uint64_t rotr64(uint64_t x, unsigned n) { return (x >> n) | (x << (64 - n)); }

static const uint8_t B2_SIGMA[12][16] = {
    {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}, {14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3},
    {11,8,12,0,5,2,15,13,10,14,3,6,7,1,9,4}, {7,9,3,1,13,12,11,14,2,6,5,10,4,0,15,8},
    {9,0,5,7,2,4,10,15,14,1,11,12,6,8,3,13}, {2,12,6,10,0,11,8,3,4,13,7,5,15,14,1,9},
    {12,5,1,15,14,13,4,10,0,7,6,3,9,2,8,11}, {13,11,7,14,12,1,3,9,5,0,15,4,8,6,2,10},
    {6,15,14,9,11,3,0,8,12,2,13,7,1,4,10,5}, {10,2,8,4,7,6,1,5,15,11,9,14,3,12,13,0},
    {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15}, {14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3}
};

/* ---------------- RFC 7693 BLAKE2s-256 ---------------- */
static const uint32_t B2S_IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};
static void b2s_compress(uint32_t h[8], const uint8_t blk[64], uint64_t t, int last) {
    uint32_t v[16], m[16];
    for (int i = 0; i < 8; i++) { v[i] = h[i]; v[i + 8] = B2S_IV[i]; }
    v[12] ^= (uint32_t)t; v[13] ^= (uint32_t)(t >> 32);
    if (last) v[14] = ~v[14];
    for (int i = 0; i < 16; i++) m[i] = load32le(blk + 4 * i);
#define G32(r,i,a,b,c,d) do { \
    a = a + b + m[B2_SIGMA[r][2*i]]; d = rotr32(d ^ a, 16); \
    c = c + d; b = rotr32(b ^ c, 12); \
    a = a + b + m[B2_SIGMA[r][2*i+1]]; d = rotr32(d ^ a, 8); \
    c = c + d; b = rotr32(b ^ c, 7); \
} while(0)
    for (int r = 0; r < 10; r++) {
        G32(r,0,v[0],v[4],v[8],v[12]);  G32(r,1,v[1],v[5],v[9],v[13]);
        G32(r,2,v[2],v[6],v[10],v[14]); G32(r,3,v[3],v[7],v[11],v[15]);
        G32(r,4,v[0],v[5],v[10],v[15]); G32(r,5,v[1],v[6],v[11],v[12]);
        G32(r,6,v[2],v[7],v[8],v[13]);  G32(r,7,v[3],v[4],v[9],v[14]);
    }
#undef G32
    for (int i = 0; i < 8; i++) h[i] ^= v[i] ^ v[i + 8];
}
static void b2s_midstate(uint32_t mid[8], const uint8_t key[32]) {
    uint8_t blk[64]; memset(blk, 0, 64); memcpy(blk, key, 32);
    for (int i = 0; i < 8; i++) mid[i] = B2S_IV[i];
    mid[0] ^= 0x01012020u;
    b2s_compress(mid, blk, 64, 0);
}
static void b2s_keyed_one(uint8_t *out, size_t outlen, const uint32_t mid[8],
                          const uint8_t tw[16], const uint8_t *in, size_t inlen) {
    uint32_t h[8]; memcpy(h, mid, sizeof(h));
    uint8_t blk[64]; memset(blk, 0, 64);
    memcpy(blk, tw, 16);
    if (inlen) memcpy(blk + 16, in, inlen);
    b2s_compress(h, blk, 64 + 16 + inlen, 1);
    uint8_t tmp[32]; for (int i = 0; i < 8; i++) store32le(tmp + 4 * i, h[i]);
    memcpy(out, tmp, outlen);
}
static void b2s_unkeyed(uint8_t out[32], const uint8_t *in, size_t inlen) {
    uint32_t h[8]; for (int i = 0; i < 8; i++) h[i] = B2S_IV[i];
    h[0] ^= 0x01010020u;
    size_t pos = 0;
    while (inlen - pos > 64) { b2s_compress(h, in + pos, pos + 64, 0); pos += 64; }
    uint8_t blk[64]; memset(blk, 0, 64);
    if (inlen > pos) memcpy(blk, in + pos, inlen - pos);
    b2s_compress(h, blk, inlen, 1);
    for (int i = 0; i < 8; i++) store32le(out + 4 * i, h[i]);
}

/* ---------------- RFC 7693 BLAKE2b-512 ---------------- */
static const uint64_t B2B_IV[8] = {
    0x6A09E667F3BCC908ULL, 0xBB67AE8584CAA73BULL, 0x3C6EF372FE94F82BULL, 0xA54FF53A5F1D36F1ULL,
    0x510E527FADE682D1ULL, 0x9B05688C2B3E6C1FULL, 0x1F83D9ABFB41BD6BULL, 0x5BE0CD19137E2179ULL
};
static void b2b_compress(uint64_t h[8], const uint8_t blk[128], uint64_t t, int last) {
    uint64_t v[16], m[16];
    for (int i = 0; i < 8; i++) { v[i] = h[i]; v[i + 8] = B2B_IV[i]; }
    v[12] ^= t; if (last) v[14] = ~v[14];
    for (int i = 0; i < 16; i++) m[i] = load64le(blk + 8 * i);
#define G64(r,i,a,b,c,d) do { \
    a = a + b + m[B2_SIGMA[r][2*i]]; d = rotr64(d ^ a, 32); \
    c = c + d; b = rotr64(b ^ c, 24); \
    a = a + b + m[B2_SIGMA[r][2*i+1]]; d = rotr64(d ^ a, 16); \
    c = c + d; b = rotr64(b ^ c, 63); \
} while(0)
    for (int r = 0; r < 12; r++) {
        G64(r,0,v[0],v[4],v[8],v[12]);  G64(r,1,v[1],v[5],v[9],v[13]);
        G64(r,2,v[2],v[6],v[10],v[14]); G64(r,3,v[3],v[7],v[11],v[15]);
        G64(r,4,v[0],v[5],v[10],v[15]); G64(r,5,v[1],v[6],v[11],v[12]);
        G64(r,6,v[2],v[7],v[8],v[13]);  G64(r,7,v[3],v[4],v[9],v[14]);
    }
#undef G64
    for (int i = 0; i < 8; i++) h[i] ^= v[i] ^ v[i + 8];
}
static void b2b_midstate(uint64_t mid[8], const uint8_t key[32], uint8_t outlen) {
    uint8_t blk[128]; memset(blk, 0, 128); memcpy(blk, key, 32);
    for (int i = 0; i < 8; i++) mid[i] = B2B_IV[i];
    mid[0] ^= 0x01012000ULL | (uint64_t)outlen;
    b2b_compress(mid, blk, 128, 0);
}
static void b2b_keyed_one(uint8_t *out, size_t outlen, const uint64_t mid[8],
                          const uint8_t tw[16], const uint8_t *in, size_t inlen) {
    uint64_t h[8]; memcpy(h, mid, sizeof(h));
    uint8_t blk[128]; memset(blk, 0, 128);
    memcpy(blk, tw, 16);
    if (inlen) memcpy(blk + 16, in, inlen);
    b2b_compress(h, blk, 128 + 16 + inlen, 1);
    uint8_t tmp[64]; for (int i = 0; i < 8; i++) store64le(tmp + 8 * i, h[i]);
    memcpy(out, tmp, outlen);
}
static void b2b_keyed_msg(uint8_t out[32], const uint8_t key[32], const uint8_t *msg, size_t mlen) {
    uint64_t h[8]; b2b_midstate(h, key, 32);
    size_t pos = 0;
    while (mlen - pos > 128) { b2b_compress(h, msg + pos, 128 + pos + 128, 0); pos += 128; }
    uint8_t blk[128]; memset(blk, 0, 128);
    if (mlen > pos) memcpy(blk, msg + pos, mlen - pos);
    b2b_compress(h, blk, 128 + mlen, 1);
    for (int i = 0; i < 4; i++) store64le(out + 8 * i, h[i]);
}

/* ---------------- 128-bit Tweak Packing (matching BonsaiX/Params.lean) ---------------- */
static void pack_tw(uint8_t tw[16], uint8_t dom, uint64_t lo, uint64_t hi_pay) {
    store64le(tw, lo);
    uint64_t hi = ((uint64_t)dom << 60) | ((uint64_t)PID << 52) | hi_pay;
    store64le(tw + 8, hi);
}
static void tw_kv(uint8_t tw[16]) { pack_tw(tw, 0x1, 0, 0); }
static void tw_k1(uint8_t tw[16]) { pack_tw(tw, 0x2, 0, 0); }
static void tw_h_subset(uint8_t tw[16], uint32_t ctrf) { pack_tw(tw, 0x3, ctrf, 0); }
static void tw_fors_prf(uint8_t tw[16], uint32_t j, uint32_t pair) { pack_tw(tw, 0x4, ((uint64_t)j << 16) | pair, 0); }
static void tw_fors_leaf(uint8_t tw[16], uint32_t j, uint32_t g) { pack_tw(tw, 0x5, ((uint64_t)j << 16) | g, 0); }
static void tw_fors_node(uint8_t tw[16], uint32_t j, uint32_t h, uint32_t u) { pack_tw(tw, 0x6, ((uint64_t)j << 24) | ((uint64_t)h << 16) | u, 0); }
static void tw_h_commit(uint8_t tw[16], uint32_t j, uint32_t lvl, uint32_t q) { pack_tw(tw, 0x7, ((uint64_t)j << 8) | (lvl << 4) | q, 0); }
static void tw_wots_prf(uint8_t tw[16], uint32_t l, uint32_t gi, uint32_t pair) { pack_tw(tw, 0x8, ((uint64_t)l << 48) | ((uint64_t)gi << 16) | pair, 0); }
static void tw_wots_chain(uint8_t tw[16], uint32_t l, uint32_t gi, uint32_t c, uint32_t step) { pack_tw(tw, 0x9, ((uint64_t)l << 48) | ((uint64_t)gi << 16) | (c << 4) | step, 0); }
static void tw_wots_otk(uint8_t tw[16], uint32_t l, uint32_t gi, uint32_t lvl, uint32_t q) { pack_tw(tw, 0xA, ((uint64_t)l << 48) | ((uint64_t)gi << 16) | (lvl << 8) | q, 0); }
static void tw_ht_node(uint8_t tw[16], uint32_t l, uint32_t tr, uint32_t h, uint32_t u) { pack_tw(tw, 0xB, ((uint64_t)l << 56) | ((uint64_t)tr << 32) | ((uint64_t)h << 16) | u, 0); }
static void tw_h_wots(uint8_t tw[16], uint32_t l, uint32_t gi, uint32_t ctrw) { pack_tw(tw, 0xC, ((uint64_t)gi << 32) | ctrw, l); }
static void tw_kdf_salt(uint8_t tw[16]) { pack_tw(tw, 0xD, 0, 0); }

/* ---------------- BonsaiX Key Expansion & Core Primitives ---------------- */
typedef struct {
    uint32_t midS_b2s[8];
    uint32_t midP_b2s[8];
    uint64_t midP_b2b[8];
    uint32_t midKv_b2s[8];
    uint8_t S[32], P[32], Kv[32], pk[40];
} bx_ctx;

static void expand_pub(uint8_t P[32], const uint8_t pk_seed[20]) {
    memcpy(P, pk_seed, 20);
    memcpy(P + 20, "BonsaiX-160", 11);
    P[31] = (uint8_t)PID;
}
static void derive_master(uint8_t S[32], uint8_t pk_seed[20], const uint8_t master[32]) {
    uint8_t tmp[32];
    const uint8_t ctxS[] = "BonsaiX-160-SK-SEED";
    const uint8_t ctxP[] = "BonsaiX-160-PK-SEED";
    b2b_keyed_msg(S, master, ctxS, sizeof(ctxS) - 1);
    b2b_keyed_msg(tmp, master, ctxP, sizeof(ctxP) - 1);
    memcpy(pk_seed, tmp, 20);
}

static void fold_wots_otk(uint8_t out[20], const bx_ctx *ctx, uint32_t l, uint32_t gi, const uint8_t pks[80][20]) {
    uint8_t lvl1[16][20], lvl2[4][20], tw[16];
    for (uint32_t q = 0; q < 16; q++) {
        tw_wots_otk(tw, l, gi, 0, q);
        b2b_keyed_one(lvl1[q], 20, ctx->midP_b2b, tw, &pks[5 * q][0], 100);
    }
    for (uint32_t q = 0; q < 4; q++) {
        tw_wots_otk(tw, l, gi, 1, q);
        b2b_keyed_one(lvl2[q], 20, ctx->midP_b2b, tw, &lvl1[4 * q][0], 80);
    }
    tw_wots_otk(tw, l, gi, 2, 0);
    b2b_keyed_one(out, 20, ctx->midP_b2b, tw, &lvl2[0][0], 80);
}
static void fold_fors_commit(uint8_t out[20], const bx_ctx *ctx, uint32_t j, const uint8_t roots[16][20]) {
    uint8_t lvl1[4][20], tw[16];
    for (uint32_t q = 0; q < 4; q++) {
        tw_h_commit(tw, j, 0, q);
        b2b_keyed_one(lvl1[q], 20, ctx->midP_b2b, tw, &roots[4 * q][0], 80);
    }
    tw_h_commit(tw, j, 1, 0);
    b2b_keyed_one(out, 20, ctx->midP_b2b, tw, &lvl1[0][0], 80);
}

static void wots_pk(uint8_t leaf[20], const bx_ctx *ctx, uint32_t l, uint32_t gi) {
    uint8_t pks[80][20], tw[16], prf[32];
    for (uint32_t c = 0; c < 80; c++) {
        tw_wots_prf(tw, l, gi, c);
        b2s_keyed_one(prf, 20, ctx->midS_b2s, tw, NULL, 0);
        uint8_t cur[20]; memcpy(cur, prf, 20);
        for (uint32_t s = 0; s < 3; s++) {
            tw_wots_chain(tw, l, gi, c, s);
            b2s_keyed_one(cur, 20, ctx->midP_b2s, tw, cur, 20);
        }
        memcpy(pks[c], cur, 20);
    }
    fold_wots_otk(leaf, ctx, l, gi, pks);
}

static int decode_wots(uint8_t d[80], const uint8_t dig[20]) {
    uint32_t sum = 0;
    for (int i = 0; i < 20; i++) {
        d[4*i+0] = (dig[i] >> 0) & 3; d[4*i+1] = (dig[i] >> 2) & 3;
        d[4*i+2] = (dig[i] >> 4) & 3; d[4*i+3] = (dig[i] >> 6) & 3;
        sum += d[4*i+0] + d[4*i+1] + d[4*i+2] + d[4*i+3];
    }
    return sum == SIGMA_WOTS;
}

static uint32_t wots_sign(uint8_t sig[80][20], const bx_ctx *ctx, uint32_t l, uint32_t gi, const uint8_t val[20]) {
    uint8_t tw[16], dig[20], d[80];
    for (uint32_t ctr = 0; ctr < (1u << 21); ctr++) {
        tw_h_wots(tw, l, gi, ctr);
        b2s_keyed_one(dig, 20, ctx->midP_b2s, tw, val, 20);
        if (decode_wots(d, dig)) {
            for (uint32_t c = 0; c < 80; c++) {
                tw_wots_prf(tw, l, gi, c);
                uint8_t cur[20];
                b2s_keyed_one(cur, 20, ctx->midS_b2s, tw, NULL, 0);
                for (uint32_t s = 0; s < (uint32_t)(3 - d[c]); s++) {
                    tw_wots_chain(tw, l, gi, c, s);
                    b2s_keyed_one(cur, 20, ctx->midP_b2s, tw, cur, 20);
                }
                memcpy(sig[c], cur, 20);
            }
            return ctr;
        }
    }
    abort();
}

static void build_ht(uint8_t root[20], uint8_t *sibs, uint8_t *mid_out,
                     const bx_ctx *ctx, uint32_t l, uint32_t tr, uint32_t height, uint32_t target_k) {
    uint32_t nleaves = 1u << height;
    uint8_t *nodes = (uint8_t *)malloc((size_t)nleaves * 20);
    for (uint32_t k = 0; k < nleaves; k++) wots_pk(nodes + (size_t)k * 20, ctx, l, (tr << height) | k);
    uint32_t cur_k = target_k, cur_n = nleaves;
    uint8_t tw[16], pair[40];
    for (uint32_t h = 1; h <= height; h++) {
        if (sibs) memcpy(sibs + (h - 1) * 20, nodes + (size_t)(cur_k ^ 1u) * 20, 20);
        cur_n >>= 1; cur_k >>= 1;
        for (uint32_t u = 0; u < cur_n; u++) {
            memcpy(pair, nodes + (size_t)(2 * u) * 20, 20);
            memcpy(pair + 20, nodes + (size_t)(2 * u + 1) * 20, 20);
            tw_ht_node(tw, l, tr, h, u);
            b2s_keyed_one(nodes + (size_t)u * 20, 20, ctx->midP_b2s, tw, pair, 40);
        }
        if (mid_out && h == 8) memcpy(mid_out, nodes + (size_t)cur_k * 20, 20);
    }
    memcpy(root, nodes, 20);
    free(nodes);
}

static int parse_subset(uint32_t *J, uint16_t x[16], const uint8_t X[32]) {
    uint16_t gf = (uint16_t)(X[4] | ((uint16_t)X[5] << 8)) & 0x3FFFu;
    if (gf != 0) return 0;
    *J = load32le(X);
    for (int m = 0; m < 16; m++) {
        int bit = 10 * m, byte = 8 + (bit >> 3), sh = bit & 7;
        uint16_t w = (uint16_t)X[byte] | ((uint16_t)X[byte + 1] << 8);
        x[m] = (w >> sh) & 0x3FFu;
    }
    return 1;
}

static void bx_keygen(bx_ctx *ctx, const uint8_t master[32]) {
    uint8_t pk_seed[20], tw[16];
    derive_master(ctx->S, pk_seed, master);
    expand_pub(ctx->P, pk_seed);
    b2s_midstate(ctx->midS_b2s, ctx->S);
    b2s_midstate(ctx->midP_b2s, ctx->P);
    b2b_midstate(ctx->midP_b2b, ctx->P, 20);
    memcpy(ctx->pk, pk_seed, 20);
    build_ht(ctx->pk + 20, NULL, NULL, ctx, 2, 0, H2, 0);
    tw_kv(tw);
    b2s_keyed_one(ctx->Kv, 32, ctx->midP_b2s, tw, ctx->pk + 20, 20);
    b2s_midstate(ctx->midKv_b2s, ctx->Kv);
}

static void bx_sign(uint8_t sig[SIG_BYTES], const bx_ctx *ctx, const uint8_t opt_rand[32],
                    const uint8_t *msg, size_t mlen, const uint8_t *l2_cache_nodes) {
    uint8_t tw[16], ksalt[32], R[32], k1[32], mu[32], X[32], in_kdf[72];
    memcpy(in_kdf, ctx->pk, 40); memcpy(in_kdf + 40, opt_rand, 32);
    tw_kdf_salt(tw);
    { uint64_t midS_b2b[8]; b2b_midstate(midS_b2b, ctx->S, 32);
      b2b_keyed_one(ksalt, 32, midS_b2b, tw, in_kdf, 72); }
    b2b_keyed_msg(R, ksalt, msg, mlen);
    tw_k1(tw); b2s_keyed_one(k1, 32, ctx->midKv_b2s, tw, R, 32);
    b2b_keyed_msg(mu, k1, msg, mlen);
    uint32_t ctrf = 0, J = 0; uint16_t x[16];
    for (ctrf = 0; ; ctrf++) {
        tw_h_subset(tw, ctrf);
        b2s_keyed_one(X, 32, ctx->midKv_b2s, tw, mu, 32);
        if (parse_subset(&J, x, X)) break;
    }
    uint8_t fors_leaves[16][20], fors_sibs[16][10][20], fors_roots[16][20], val0[20];
    uint8_t nodes[T_FORS][20], pair[40];
    for (uint32_t m = 0; m < 16; m++) {
        for (uint32_t i = 0; i < T_FORS; i++) {
            uint32_t g = m * T_FORS + i;
            uint8_t raw[20];
            tw_fors_prf(tw, J, g); b2s_keyed_one(raw, 20, ctx->midS_b2s, tw, NULL, 0);
            if (i == x[m]) memcpy(fors_leaves[m], raw, 20);
            tw_fors_leaf(tw, J, g); b2s_keyed_one(nodes[i], 20, ctx->midP_b2s, tw, raw, 20);
        }
        uint32_t ck = x[m], cn = T_FORS;
        for (uint32_t h = 1; h <= A_FORS; h++) {
            memcpy(fors_sibs[m][h - 1], nodes[ck ^ 1u], 20);
            cn >>= 1; ck >>= 1;
            for (uint32_t u = 0; u < cn; u++) {
                memcpy(pair, nodes[2*u], 20); memcpy(pair + 20, nodes[2*u+1], 20);
                tw_fors_node(tw, J, h, (m << (A_FORS - h)) + u);
                b2s_keyed_one(nodes[u], 20, ctx->midP_b2s, tw, pair, 40);
            }
        }
        memcpy(fors_roots[m], nodes[0], 20);
    }
    fold_fors_commit(val0, ctx, J, fors_roots);
    uint32_t gi0 = J, tr0 = J >> 8, k0 = J & 0xFFu;
    uint32_t gi1 = J >> 8, tr1 = J >> 16, k1_idx = (J >> 8) & 0xFFu;
    uint32_t gi2 = J >> 16, k2 = J >> 16;
    uint8_t rootL0[20], rootL1[20], rootL2[20], top_mid[20];
    uint8_t sibL0[8*20], sibL1[8*20], sibL2[16*20];
    build_ht(rootL0, sibL0, NULL, ctx, 0, tr0, H0, k0);
    build_ht(rootL1, sibL1, NULL, ctx, 1, tr1, H1, k1_idx);
    if (l2_cache_nodes) {
        /* 1-indexed binary heap of 2*65536 = 131072 nodes (leaves at [65536..131071]) */
        uint32_t idx = 65536u + k2;
        for (uint32_t h = 0; h < 16; h++) {
            memcpy(sibL2 + h * 20, l2_cache_nodes + (size_t)(idx ^ 1u) * 20, 20);
            idx >>= 1;
            if (h == 7) memcpy(top_mid, l2_cache_nodes + (size_t)idx * 20, 20);
        }
        memcpy(rootL2, l2_cache_nodes + 20, 20);
    } else {
        build_ht(rootL2, sibL2, top_mid, ctx, 2, 0, H2, k2);
    }
    uint8_t wsig[3][80][20];
    uint32_t ctrw[3];
    ctrw[0] = wots_sign(wsig[0], ctx, 0, gi0, val0);
    ctrw[1] = wots_sign(wsig[1], ctx, 1, gi1, rootL0);
    ctrw[2] = wots_sign(wsig[2], ctx, 2, gi2, rootL1);
    size_t pos = 0;
    memcpy(sig + pos, R, 32); pos += 32;
    store32le(sig + pos, ctrf); pos += 4;
    for (int l = 0; l < 3; l++) { store32le(sig + pos, ctrw[l]); pos += 4; }
    memcpy(sig + pos, val0, 20); pos += 20;
    memcpy(sig + pos, rootL0, 20); pos += 20;
    memcpy(sig + pos, rootL1, 20); pos += 20;
    memcpy(sig + pos, top_mid, 20); pos += 20;
    for (int m = 0; m < 16; m++) { memcpy(sig + pos, fors_leaves[m], 20); pos += 20; }
    for (int l = 0; l < 3; l++) for (int c = 0; c < 80; c++) { memcpy(sig + pos, wsig[l][c], 20); pos += 20; }
    for (int w = 0; w < 10; w++) {
        for (int m = 0; m < 16; m++) { memcpy(sig + pos, fors_sibs[m][w], 20); pos += 20; }
        if (w < 8) {
            memcpy(sig + pos, sibL0 + w * 20, 20); pos += 20;
            memcpy(sig + pos, sibL1 + w * 20, 20); pos += 20;
            memcpy(sig + pos, sibL2 + w * 20, 20); pos += 20;
            memcpy(sig + pos, sibL2 + (8 + w) * 20, 20); pos += 20;
        }
    }
    if (pos != SIG_BYTES) abort();
}

static int bx_verify(const uint8_t pk[PK_BYTES], const uint8_t *msg, size_t mlen, const uint8_t sig[SIG_BYTES]) {
    bx_ctx ctx; memset(&ctx, 0, sizeof(ctx));
    expand_pub(ctx.P, pk);
    b2s_midstate(ctx.midP_b2s, ctx.P);
    b2b_midstate(ctx.midP_b2b, ctx.P, 20);
    uint8_t tw[16], k1[32], mu[32], X[32];
    tw_kv(tw); b2s_keyed_one(ctx.Kv, 32, ctx.midP_b2s, tw, pk + 20, 20);
    b2s_midstate(ctx.midKv_b2s, ctx.Kv);
    uint32_t ctrf = load32le(sig + 32), ctrw[3];
    for (int l = 0; l < 3; l++) { ctrw[l] = load32le(sig + 36 + 4*l); if (ctrw[l] >= (1u << 21)) return 0; }
    tw_k1(tw); b2s_keyed_one(k1, 32, ctx.midKv_b2s, tw, sig, 32);
    b2b_keyed_msg(mu, k1, msg, mlen);
    tw_h_subset(tw, ctrf); b2s_keyed_one(X, 32, ctx.midKv_b2s, tw, mu, 32);
    uint32_t J = 0; uint16_t x[16];
    if (!parse_subset(&J, x, X)) return 0;
    const uint8_t *ckpt = sig + 48;
    uint8_t F[16][20];
    for (uint32_t m = 0; m < 16; m++) {
        tw_fors_leaf(tw, J, m * T_FORS + x[m]);
        b2s_keyed_one(F[m], 20, ctx.midP_b2s, tw, sig + 128 + m * 20, 20);
    }
    uint32_t gi[3] = {J, J >> 8, J >> 16};
    uint8_t leaf[3][20], dig[20], d[80], pks[80][20];
    for (uint32_t l = 0; l < 3; l++) {
        tw_h_wots(tw, l, gi[l], ctrw[l]);
        b2s_keyed_one(dig, 20, ctx.midP_b2s, tw, ckpt + l * 20, 20);
        if (!decode_wots(d, dig)) return 0;
        for (uint32_t c = 0; c < 80; c++) {
            uint8_t cur[20]; memcpy(cur, sig + 448 + (l * 80 + c) * 20, 20);
            for (uint32_t s = 3 - d[c]; s < 3; s++) {
                tw_wots_chain(tw, l, gi[l], c, s);
                b2s_keyed_one(cur, 20, ctx.midP_b2s, tw, cur, 20);
            }
            memcpy(pks[c], cur, 20);
        }
        fold_wots_otk(leaf[l], &ctx, l, gi[l], pks);
    }
    uint8_t L0[20], L1[20], L2lo[20], L2hi[20], pair[40];
    memcpy(L0, leaf[0], 20); memcpy(L1, leaf[1], 20);
    memcpy(L2lo, leaf[2], 20); memcpy(L2hi, ckpt + 60, 20);
    uint32_t tr0 = J >> 8, k0 = J & 0xFFu, tr1 = J >> 16, k1_i = (J >> 8) & 0xFFu, k2 = J >> 16;
    size_t pos = 5248;
    for (uint32_t w = 0; w < 10; w++) {
        uint32_t h = w + 1;
        for (uint32_t m = 0; m < 16; m++) {
            const uint8_t *sib = sig + pos; pos += 20;
            if ((x[m] >> w) & 1u) { memcpy(pair, sib, 20); memcpy(pair + 20, F[m], 20); }
            else                  { memcpy(pair, F[m], 20); memcpy(pair + 20, sib, 20); }
            tw_fors_node(tw, J, h, (m << (A_FORS - h)) + (x[m] >> h));
            b2s_keyed_one(F[m], 20, ctx.midP_b2s, tw, pair, 40);
        }
        if (w < 8) {
            const uint8_t *s0 = sig + pos; pos += 20;
            const uint8_t *s1 = sig + pos; pos += 20;
            const uint8_t *s2l = sig + pos; pos += 20;
            const uint8_t *s2h = sig + pos; pos += 20;
            if ((k0 >> w) & 1u)   { memcpy(pair, s0, 20);  memcpy(pair + 20, L0, 20); }
            else                  { memcpy(pair, L0, 20);  memcpy(pair + 20, s0, 20); }
            tw_ht_node(tw, 0, tr0, h, k0 >> h); b2s_keyed_one(L0, 20, ctx.midP_b2s, tw, pair, 40);
            if ((k1_i >> w) & 1u) { memcpy(pair, s1, 20);  memcpy(pair + 20, L1, 20); }
            else                  { memcpy(pair, L1, 20);  memcpy(pair + 20, s1, 20); }
            tw_ht_node(tw, 1, tr1, h, k1_i >> h); b2s_keyed_one(L1, 20, ctx.midP_b2s, tw, pair, 40);
            if ((k2 >> w) & 1u)   { memcpy(pair, s2l, 20); memcpy(pair + 20, L2lo, 20); }
            else                  { memcpy(pair, L2lo, 20); memcpy(pair + 20, s2l, 20); }
            tw_ht_node(tw, 2, 0, h, k2 >> h); b2s_keyed_one(L2lo, 20, ctx.midP_b2s, tw, pair, 40);
            if ((k2 >> (8 + w)) & 1u) { memcpy(pair, s2h, 20); memcpy(pair + 20, L2hi, 20); }
            else                      { memcpy(pair, L2hi, 20); memcpy(pair + 20, s2h, 20); }
            tw_ht_node(tw, 2, 0, 9 + w, k2 >> (9 + w)); b2s_keyed_one(L2hi, 20, ctx.midP_b2s, tw, pair, 40);
        }
    }
    uint8_t val0[20]; fold_fors_commit(val0, &ctx, J, F);
    uint8_t diff = 0;
    for (int i = 0; i < 20; i++) {
        diff |= val0[i] ^ ckpt[i]; diff |= L0[i] ^ ckpt[20 + i];
        diff |= L1[i] ^ ckpt[40 + i]; diff |= L2lo[i] ^ ckpt[60 + i];
        diff |= L2hi[i] ^ pk[20 + i];
    }
    return diff == 0;
}

static void print_hex(const uint8_t *b, size_t n) {
    for (size_t i = 0; i < n; i++) printf("%02x", b[i]);
}

int main(void) {
    uint8_t rfc[32]; b2s_unkeyed(rfc, (const uint8_t *)"abc", 3);
    const uint8_t exp_abc[32] = {
        0x50,0x8c,0x5e,0x8c,0x32,0x7c,0x14,0xe2,0xe1,0xa7,0x2b,0xa3,0x4e,0xeb,0x45,0x2f,
        0x37,0x45,0x8b,0x20,0x9e,0xd6,0x3a,0x29,0x4d,0x99,0x9b,0x4c,0x86,0x67,0x59,0x82
    };
    if (memcmp(rfc, exp_abc, 32) != 0) { fprintf(stderr, "RFC 7693 BLAKE2s self-test FAILED!\n"); return 1; }
    printf("RFC 7693 BLAKE2s-256(\"abc\") self-test: PASS\n");

    uint8_t master[32], opt[32], sig[SIG_BYTES];
    for (int i = 0; i < 32; i++) { master[i] = (uint8_t)i; opt[i] = (uint8_t)(0xA0 + i); }
    bx_ctx ctx;
    uint8_t pk_seed[20], tw[16], pair[40];
    derive_master(ctx.S, pk_seed, master);
    expand_pub(ctx.P, pk_seed);
    b2s_midstate(ctx.midS_b2s, ctx.S);
    b2s_midstate(ctx.midP_b2s, ctx.P);
    b2b_midstate(ctx.midP_b2b, ctx.P, 20);
    /* Build full 1-indexed binary heap for L2 (2.5 MiB cache) once */
    uint8_t *heap = (uint8_t *)malloc(131072u * 20u);
    for (uint32_t k = 0; k < 65536u; k++) wots_pk(heap + (size_t)(65536u + k) * 20u, &ctx, 2, k);
    for (uint32_t h = 1; h <= 16; h++) {
        uint32_t base = 1u << (16 - h);
        for (uint32_t u = 0; u < base; u++) {
            uint32_t node = base + u;
            memcpy(pair, heap + (size_t)(2 * node) * 20u, 20);
            memcpy(pair + 20, heap + (size_t)(2 * node + 1) * 20u, 20);
            tw_ht_node(tw, 2, 0, h, u);
            b2s_keyed_one(heap + (size_t)node * 20u, 20, ctx.midP_b2s, tw, pair, 40);
        }
    }
    memcpy(ctx.pk, pk_seed, 20);
    memcpy(ctx.pk + 20, heap + 20, 20);
    tw_kv(tw); b2s_keyed_one(ctx.Kv, 32, ctx.midP_b2s, tw, ctx.pk + 20, 20);
    b2s_midstate(ctx.midKv_b2s, ctx.Kv);
    printf("PK (40 B): "); print_hex(ctx.pk, PK_BYTES); printf("\n");

    const char *msgs[2] = {"", "BonsaiX-0x61"};
    for (int t = 0; t < 2; t++) {
        size_t ml = strlen(msgs[t]);
        bx_sign(sig, &ctx, opt, (const uint8_t *)msgs[t], ml, heap);
        int ok = bx_verify(ctx.pk, (const uint8_t *)msgs[t], ml, sig);
        uint8_t sighash[32]; b2s_unkeyed(sighash, sig, SIG_BYTES);
        printf("KAT %d (\"%s\", %zu B): verify=%s sig_b2s=", t, msgs[t], ml, ok ? "PASS" : "FAIL");
        print_hex(sighash, 32); printf(" ctr_f=%u ctr_w=(%u,%u,%u)\n",
            load32le(sig + 32), load32le(sig + 36), load32le(sig + 40), load32le(sig + 44));
        if (!ok) return 1;
        size_t offsets[] = {0, 32, 36, 48, 128, 448, 5248, SIG_BYTES - 1};
        for (size_t k = 0; k < sizeof(offsets)/sizeof(offsets[0]); k++) {
            sig[offsets[k]] ^= 1;
            if (bx_verify(ctx.pk, (const uint8_t *)msgs[t], ml, sig)) {
                fprintf(stderr, "Negative test FAILED at offset %zu!\n", offsets[k]);
                return 1;
            }
            sig[offsets[k]] ^= 1;
        }
    }
    free(heap);
    printf("All positive + 16 negative conformance tests: PASS\n");
    return 0;
}
