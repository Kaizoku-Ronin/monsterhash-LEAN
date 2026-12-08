"""E5: the round count, from the measurements of E1-E4.

Cheapest known algebraic attack on a preimage (the CICO problem on the first block):
guess the fold signs, solve each fixed-sign system of two equations in the two rate words,
keep the solution whose signs match (E4 runs it at a toy prime).  Its work is at least
    (number of sign patterns) x D,
D = the number of solutions of one fixed-sign system.  Counted in field operations, with
cost 1 per solution (attacker-favourable: real solvers pay more):
  * sign patterns: 2^(5r - 1).  E3: of the 80 signs per call, only round 1's first fold is
    fixed by the initial value; the other 79 are unbiased and uncorrelated.
  * D = Bezout(r) / 4, Bezout(r) = deg a(r) * deg b(r) from E1's formal degrees (exact for
    r <= 5 at both primes), D / Bezout = 1/4 from E2 (1/2 after round 1, 1/4 at every later
    step measured).
  * XORs counted as additions: attacker-favourable, since the real XORs have no low-degree
    form over F_p.
The generic attack on the sponge costs 2^127 permutation calls; one call is 240 + 96 = 336
multiplications, about 2^8.4 field operations, so the threshold is 2^135.4 field operations.
Model A charges the attacker for the signs; model B (pessimistic) assumes he gets all
signs free.
"""

import math

from e1_formal import formal
from model import ref

F = formal(ref.R)
thr = 127 + math.log2(336)
print(f"threshold: 2^127 calls = 2^{thr:.1f} field operations")
print(" r | log2 Bezout | log2 D | model A: + signs | model B: D only")
minA = minB = None
for r, d in enumerate(F, 1):
    lb = math.log2(d[0] * d[1])
    lD = lb - (1 if r == 1 else 2)
    A = lD + (5 * r - 1)
    B = lD
    if minA is None and A >= thr:
        minA = r
    if minB is None and B >= thr:
        minB = r
    print(f"{r:2d} | {lb:11.1f} | {lD:6.1f} | {A:16.1f} | {B:15.1f}")
print(f"rounds needed: model A {minA}, model B {minB}; v1.0 has {ref.R}: "
      f"margin {ref.R - minA} and {ref.R - minB} rounds")
