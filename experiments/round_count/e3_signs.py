"""E3: the 80 fold signs of one call of v1.0's real permutation (true signs, true XORs).

Inputs are those of a preimage attack on the first block: the capacity holds v1.0's initial
value and the rate is random.  For each of the 80 fold calls (16 rounds x 5 folds) we record
sigma = sign(x - m) * sign(y - m) and report:
  * signs that never change (an attacker gets them for free);
  * the largest bias |Pr[+1] - 1/2| among the others, against the sampling noise;
  * the largest pairwise correlation;
  * the empirical entropy of the first k signs, for k up to 16.
Usage: python3 e3_signs.py [N] [mode], mode 'cico' (default) or 'random' (whole state random).
"""

import math
import random
import sys
from collections import Counter

import model
from model import ref

N = int(sys.argv[1]) if len(sys.argv) > 1 else 1 << 15
mode = sys.argv[2] if len(sys.argv) > 2 else "cico"
rng = random.Random(20261203)
rows = []
for _ in range(N):
    if mode == "cico":
        s = (rng.randrange(ref.P), rng.randrange(ref.P), ref.IV[2], ref.IV[3])
    else:
        s = tuple(rng.randrange(ref.P) for _ in range(4))
    rows.append(model.real_perm_signs(s)[1])

K = len(rows[0])
plus = [sum(1 for r in rows if r[j] == 1) for j in range(K)]
const = [j for j in range(K) if plus[j] in (0, N)]
noise = 0.5 / math.sqrt(N)
bias = sorted(((abs(plus[j] / N - 0.5), j) for j in range(K) if j not in const), reverse=True)
print(f"mode {mode}, N = {N} calls, {K} signs per call")
print(f"constant signs: {[(j // 5, j % 5) for j in const]} (round, fold)")
print(f"largest bias: {bias[0][0]:.4f} at (round {bias[0][1] // 5}, fold {bias[0][1] % 5}); "
      f"sampling noise 1 sd = {noise:.4f}; next: {[round(b, 4) for b, _ in bias[1:4]]}")
# pairwise correlations among the non-constant signs
idx = [j for j in range(K) if j not in const]
cols = {j: [r[j] for r in rows] for j in idx}
mean = {j: sum(cols[j]) / N for j in idx}
best = (0.0, None)
for x in range(len(idx)):
    for y in range(x + 1, len(idx)):
        i, j = idx[x], idx[y]
        cov = sum(u * v for u, v in zip(cols[i], cols[j])) / N - mean[i] * mean[j]
        sd = math.sqrt((1 - mean[i] ** 2) * (1 - mean[j] ** 2))
        c = abs(cov / sd)
        if c > best[0]:
            best = (c, (i, j))
npairs = len(idx) * (len(idx) - 1) // 2
print(f"largest |correlation| over {npairs} pairs: {best[0]:.4f} between "
      f"{[(k // 5, k % 5) for k in best[1]]}; noise 1 sd = {1 / math.sqrt(N):.4f}, "
      f"expected max about {math.sqrt(2 * math.log(npairs)) / math.sqrt(N):.4f}")
# entropy of the first k non-constant signs
print("entropy of the first k non-constant signs, in bits (plug-in estimate):")
for k in (4, 8, 12, 16):
    cnt = Counter(tuple(r[j] for j in idx[:k]) for r in rows)
    H = -sum(c / N * math.log2(c / N) for c in cnt.values())
    print(f"  k={k:2d}: {H:.2f} bits, {len(cnt)} distinct patterns of {min(N, 2 ** k)} possible")
