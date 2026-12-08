#!/usr/bin/env python3
"""Exact-rational mathematical verification for BonsaiX (PID = 0x61).

BonsaiX = BLINCS 0x60 architecture enlarged to Bonsai Custody's target:
  - Unmodified RFC 7693 keyed BLAKE2s-256 + BLAKE2b-512
  - n = 20 B (160-bit nodes), PK = 40 B, kappa = 32 B (256-bit keys/digests)
  - q_s = 2^28 (268,435,456 signatures, matching Bonsai Custody)
  - Hypertree: d = 3, h = 32 = 8 + 8 + 16 (2^32 slots, matching Bonsai Custody)
  - FORS: k = 16 trees of height a = 10 (1,024 leaves/tree) + g_f = 14-bit grinding
  - WOTS+C: w = 4, L = 80 chains, constant verifier-step sum Sigma = 92
  - Single-compression Fold5/Fold4 in 128 B BLAKE2b: 80 -> 16 -> 4 -> 1 (21 calls),
    FORS 16 -> 4 -> 1 (5 calls)
"""
from fractions import Fraction as F
import math

PID = 0x61
N_BYTES = 20        # 160-bit nodes
K_BYTES = 32        # 256-bit keys / digests
H_LAYERS = (8, 8, 16)
H_TOTAL = sum(H_LAYERS)
D_LAYERS = len(H_LAYERS)
K_FORS = 16
A_FORS = 10
G_FORS = 14
W_WOTS = 4
L_WOTS = 80
SIGMA_WOTS = 92
Q_CAP = 1 << 28     # 268,435,456 (Bonsai Custody budget)

# 1. Exact wire size (wave-major streaming + 4 parallel checkpoints)
WIRE_HEADER = 32 + 4 + 3 * 4 + 4 * N_BYTES               # R(32) + ctr_f(4) + 3*ctr_w(12) + 4*ckpt(80) = 128 B
WIRE_FORS_LEAVES = K_FORS * N_BYTES                       # 16 * 20 = 320 B
WIRE_WOTS = D_LAYERS * L_WOTS * N_BYTES                   # 3 * 80 * 20 = 4,800 B
WIRE_SIBLINGS = (K_FORS * A_FORS + H_TOTAL) * N_BYTES     # (160 + 32) * 20 = 3,840 B
WIRE_BYTES = WIRE_HEADER + WIRE_FORS_LEAVES + WIRE_WOTS + WIRE_SIBLINGS
assert WIRE_BYTES == 9088, f"Expected 9088, got {WIRE_BYTES}"

# 2. Exact WOTS+C slice cardinality |S_{80, 4, 92}|
dp = [0] * (SIGMA_WOTS + 1)
dp[0] = 1
for _ in range(L_WOTS):
    ndp = [0] * (SIGMA_WOTS + 1)
    for s in range(SIGMA_WOTS + 1):
        if dp[s]:
            for d in range(W_WOTS):
                if s + d <= SIGMA_WOTS:
                    ndp[s + d] += dp[s]
    dp = ndp
SLICE_CARD = dp[SIGMA_WOTS]
SLICE_BITS = math.log2(SLICE_CARD)
WOTS_TRIES = (1 << 160) / SLICE_CARD
WOTS_FAIL_BITS = (1 << 21) * (-math.log2(1.0 - SLICE_CARD / (1 << 160)))

# 3. Exact FORS occupancy (Poisson averaged ITSR + 14-bit grinding)
def fors_bits(qs: int) -> float:
    lam = qs / (1 << H_TOTAL)
    t = 1 << A_FORS
    total = 0.0
    r_max = max(60, int(lam + 15 * math.sqrt(max(lam, 1.0)) + 40))
    for r in range(1, r_max + 1):
        log_pr = r * math.log(lam) - lam - math.lgamma(r + 1)
        if log_pr < -600:
            continue
        p = 1.0 - ((1.0 - 1.0 / t) ** r)
        if p > 0:
            total += math.exp(log_pr + K_FORS * math.log(p))
    return -math.log2(total) + G_FORS

FORS_2E28 = fors_bits(Q_CAP)
FORS_1E9  = fors_bits(10**9)
FORS_1E10 = fors_bits(10**10)

# 4. Exact 64 B compression counts (midstate cached per key)
# Verify:
#   BLAKE2s (midstate):
#     preamble: K_1 (1) + H_SUBSET (1) = 2  (+1 K_V if uncached)
#     FORS: 16 leaves + 160 nodes = 176
#     WOTS: 3 * (1 H_WOTS + 92 chain) = 279
#     HT: 32 nodes
#     Total Verify B2s = 2 + 176 + 279 + 32 = 489 (+1 K_V = 490)
#   BLAKE2b (midstate):
#     preamble: H_MSG (1 for |M| <= 128 B)
#     FORS Fold4: 4 + 1 = 5
#     WOTS Fold5/Fold4: 3 * (16 + 4 + 1) = 63
#     Total Verify B2b = 1 + 5 + 63 = 69 (exact!)
VER_B2S_CACHED = 2 + K_FORS * (1 + A_FORS) + D_LAYERS * (1 + SIGMA_WOTS) + H_TOTAL
VER_B2S_RAW_KV = VER_B2S_CACHED + 1
VER_B2B = 1 + 5 + D_LAYERS * 21
assert VER_B2S_CACHED == 489 and VER_B2S_RAW_KV == 490 and VER_B2B == 69

# Sign (2.5 MiB top-tree cache h=1..16, baseline schedule without chain caching):
#   Preamble: KDF_SALT (1 B2s) + K_1 (1 B2s) + H_SALT (1 B2b) + H_MSG (1 B2b) + 16,384 H_SUBSET (B2s)
#   FORS (16 * 2^10): 16 * (512 PRF + 1024 leaf + 1023 node) = 40,944 B2s + 5 B2b
#   L0 + L1 subtrees (256 + 256 = 512 leaves):
#     per leaf: 40 PRF + 240 chain + 21 B2b Fold5 + 1 HT_NODE = 281 B2s + 21 B2b
#     512 leaves -> 143,872 B2s + 10,752 B2b (actually 510 HT_NODE -> 143,870 B2s)
#   L2 active sibling (1 leaf): 40 PRF + 240 chain = 280 B2s + 21 B2b
#   3x WOTS+C sign (baseline, no chain capture): 3 * (40 PRF + 148 chain) = 564 B2s
#   WOTS+C grinding: 3 * WOTS_TRIES B2s
SIGN_B2S = 2 + (1 << G_FORS) + 40944 + (512 * 280 + 510) + 280 + 564 + round(3 * WOTS_TRIES)
SIGN_B2B = 2 + 5 + 512 * 21 + 21
KEYGEN_B2S = (1 << 16) * 280 + ((1 << 16) - 1)
KEYGEN_B2B = (1 << 16) * 21

# 5. Cortex-M33 (100 MHz) & zk.golf F2-R1CS models (identical to BLINCS_COMPARISON.tex)
R1CS_B2S, R1CS_B2B = 14711, 35877
M33_B2S, M33_B2B, M33_OVH = 1082.0, 3600.0, 30000.0
R1CS_VER = VER_B2S_CACHED * R1CS_B2S + VER_B2B * R1CS_B2B
R1CS_VER_SETUP = (VER_B2S_RAW_KV + 1) * R1CS_B2S + (VER_B2B + 1) * R1CS_B2B
M33_VER_MS = (VER_B2S_CACHED * M33_B2S + VER_B2B * M33_B2B + M33_OVH) / 1e5
M33_SIGN_S = (SIGN_B2S * M33_B2S + SIGN_B2B * M33_B2B) / 1e8

# 6. Classical (Theorem 2, 160-bit N = 2^160) & QROM (Theorem 5) concrete bounds
N160 = 1 << 160
D256 = 1 << 256
C160 = K_FORS * (1 + A_FORS) + 5 + D_LAYERS * (1 + SIGMA_WOTS + 21) + H_TOTAL  # 555
assert C160 == 555
W160 = 208
A1_2E28 = F(1, int(2**FORS_2E28))

def thm2(qc: int, cm: int = 1) -> float:
    q0 = qc + 3 + cm
    R1 = 2 + Q_CAP * (2 * cm + 2)
    Rpriv = 1 + Q_CAP * cm
    t160 = (2 * qc + C160 + W160) / N160
    tfors = (qc + 1) * (2.0 ** (-FORS_2E28))
    t256 = (R1 * (R1 - 1) // 2 + 2 * R1 + q0 * (Rpriv + Q_CAP * (cm + 1) + 3) + Q_CAP * (cm + 2) * qc) / D256
    return min(1.0, t160 + tfors + t256)

def thm5(Q: int, U: int = 1, cm: int = 1) -> float:
    s = U * Q_CAP
    q0 = Q + 3 + cm
    q = Q + (VER_B2S_CACHED + VER_B2B) + cm
    R = 2 * U + s * (2 * cm + 2)
    Rpriv = U + s * cm
    a = (U * (U - 1) // 2) / N160
    b = (R * (R - 1) // 2 + 2 * U * R) / D256
    au = (2.0 ** (-FORS_2E28)) * (U ** 0.25 if U > 1 else 1.0)
    L = 4 * q * q / N160 + ((2 * q + math.sqrt(C160)) ** 2) / N160 + 4 * q * q * au + 4 * q0 * q0 * (s * (cm + 1) + 3 * U) / D256
    e0 = 2 * s * (4 + 2 * cm) * math.sqrt(Q / D256) + 2 * q0 * math.sqrt(Rpriv / D256)
    return min(1.0, a + (math.sqrt(min(1.0, L + b)) + e0) ** 2)

print("=== BonsaiX (PID = 0x61) EXACT MATHEMATICAL VERIFICATION ===")
print(f"Wire size:    {WIRE_BYTES:,} B (PK = {2*N_BYTES} B, PK+Sig = {WIRE_BYTES + 2*N_BYTES:,} B)")
print(f"WOTS+C slice: |S_{{80,4,92}}| = {SLICE_CARD} (2^{SLICE_BITS:.2f}, {WOTS_TRIES:.2f} tries/layer, fail < 2^-{WOTS_FAIL_BITS:.1f})")
print(f"FORS bits:    q_s=2^28 -> {FORS_2E28:.2f} b | q_s=10^9 -> {FORS_1E9:.2f} b | q_s=10^10 -> {FORS_1E10:.2f} b")
print(f"Verify (64B): {VER_B2S_CACHED} B2s + {VER_B2B} B2b = {VER_B2S_CACHED + VER_B2B} comps (C160 = {C160})")
print(f"Sign (2.5MiB):{SIGN_B2S:,} B2s + {SIGN_B2B:,} B2b = {SIGN_B2S + SIGN_B2B:,} comps")
print(f"KeyGen:       {KEYGEN_B2S:,} B2s + {KEYGEN_B2B:,} B2b = {KEYGEN_B2S + KEYGEN_B2B:,} comps")
print(f"F2-R1CS:      {R1CS_VER/1e6:.2f}M midstate ({R1CS_VER_SETUP/1e6:.2f}M w/ setup)")
print(f"Cortex-M33:   Verify = {M33_VER_MS:.2f} ms | Sign (cached) = {M33_SIGN_S:.2f} s")
print(f"Thm 2 (U=1):  q_c=2^80 -> 2^{math.log2(thm2(1<<80)):.2f} | q_c=2^158 -> 2^{math.log2(thm2(1<<158)):.2f}")
print(f"Thm 5 QROM:   U=1,Q=2^60 -> 2^{math.log2(thm5(1<<60)):.2f} | U=1,Q=2^75 -> 2^{math.log2(thm5(1<<75)):.2f} | U=2^40,Q=2^60 -> 2^{math.log2(thm5(1<<60, 1<<40)):.2f}")
print("ALL ASSERTIONS PASSED.")
