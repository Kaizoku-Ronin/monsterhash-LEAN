"""E6: the round count of the high-security tier, MonsterHash-521 (draft of 7 December 2026).

E5's cost model, unchanged, applied to the tier: p = 2^521 - 1, the same round structure, and
round keys derived as in v1.0 (reference/monsterhash_521.py).  The model depends on p only
through the threshold, and on the keys only through which matrix entries are zero, so E1-E3's
measurements carry over as they are.

The tier claims 2^256: its 64-byte digest gives 2^256 collisions, while the 1042-bit capacity
puts the generic attack on the sponge at 2^521.  The threshold is therefore 2^256 calls of an
r-round permutation, each 21 multiplications per round (15 full, 6 by small constants): E5's
336 for v1.0's 16 rounds, 609 for the tier's 29, so about 2^265.2 field operations.  v1.0's
rule is model B's count plus one round, which gave v1.0 its 16 rounds.  For comparison the
script also prints what the full 2^521 would need, and checks that the same code gives v1.0's
counts at 2^127.
"""

import math
import os
import sys
from types import SimpleNamespace

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "..", "reference"))

import e1_formal  # noqa: E402
import monsterhash_521 as tier  # noqa: E402

RMAX = 60
# the tier's key derivation, carried past its 29 rounds to show the 2^521 count as well
e1_formal.ref = SimpleNamespace(P=tier.P,
                                KEYS=[(tier.action(tier.round_key(i)), 0) for i in range(RMAX)])
assert all(e1_formal.ref.KEYS[i][0] == tier.KEYS[i][0] for i in range(tier.R))
F = e1_formal.formal(RMAX)


def thr(target, r):
    """The generic attack: 2^target calls of an r-round permutation, 21 multiplications a round."""
    return target + math.log2(21 * r)


def needed(target):
    minA = minB = None
    rows = []
    for r, d in enumerate(F, 1):
        lb = math.log2(d[0] * d[1])
        lD = lb - (1 if r == 1 else 2)
        A, B = lD + (5 * r - 1), lD
        if minA is None and A >= thr(target, r):
            minA = r
        if minB is None and B >= thr(target, r):
            minB = r
        rows.append((r, lb, lD, A, B))
    return minA, minB, rows


minA, minB, rows = needed(256)
print(f"threshold: 2^256 calls = 2^{thr(256, tier.R):.1f} field operations at {tier.R} rounds")
print(" r | threshold | log2 Bezout | log2 D | model A: + signs | model B: D only")
for r, lb, lD, A, B in rows[:minB + 2]:
    print(f"{r:2d} | {thr(256, r):9.1f} | {lb:11.1f} | {lD:6.1f} | {A:16.1f} | {B:15.1f}")
print(f"rounds needed at 2^256: model A {minA}, model B {minB}; the rule gives {minB + 1}; "
      f"the tier has {tier.R}")
assert tier.R == minB + 1
minA5, minB5, _ = needed(521)
print(f"for comparison, 2^521: model A {minA5}, model B {minB5}, rule {minB5 + 1}")
minA1, minB1, _ = needed(127)
print(f"check: 2^127 with these keys: model A {minA1}, model B {minB1} (E5: 10 and 15 for v1.0)")
assert (minA1, minB1) == (10, 15)
