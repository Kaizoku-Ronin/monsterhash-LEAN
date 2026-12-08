"""E2: how many solutions do reduced-round preimage systems have?

The preimage problem on the first block: the capacity holds v1.0's initial value, the rate
(x, y) is unknown, and two output words must hit random targets.  With every fold sign
fixed and the XORs replaced by additions (model.py), this is a system f(x, y) = g(x, y) = 0
of two polynomials.  Its number of solutions over the algebraic closure, D, is what a
Groebner-basis or resultant attack has to handle.  Bezout's theorem bounds it by
deg f * deg g; a structure that made D much smaller would make the attack cheaper.

We compute D as the degree of the resultant Res_y(f, g), after a random linear change of
coordinates (x, y) -> (x + k*y, y) so that no solutions sit at infinity in the y-direction.
The system is taken at several points: after one full round (the rate words a, b), then
after each Feistel step of round 2 (the two words that step produced).

Usage: python3 e2_solutions.py [max_stage] [p_bits]
"""

import random
import sys
import time

from flint import nmod_mpoly_ctx

import model
from model import ref

max_stage = int(sys.argv[1]) if len(sys.argv) > 1 else 3
p = (1 << 61) - 1
rng = random.Random(7)
ctx = nmod_mpoly_ctx.get(("x", "y"), modulus=p, ordering="lex")
x, y = ctx.gens()
k = rng.randrange(1, p)
X, Y = x + k * y, y                       # generic coordinates
signs = [rng.choice((1, -1)) for _ in range(10)]
m = p // 2


def system_after_round1():
    s = (X, Y, ctx.constant(ref.IV[2] % p), ctx.constant(ref.IV[3] % p))
    return model.round_model(s, 0, iter(signs[:5]), p, m)


def stages():
    """Yield (label, f, g): the two words to constrain at each stage."""
    s = system_after_round1()
    yield "round 1: rate words a, b", s[0], s[1]
    A, _ = ref.KEYS[1]
    A = [v % p for v in A]
    a, b, c, d = s
    a, b, c, d = (a * A[0] + b * A[2], a * A[1] + b * A[3],
                  c * A[0] + d * A[2], c * A[1] + d * A[3])
    sg = iter(signs[5:])
    for j in range(4):
        fx, fy = model.fold(c, d, next(sg), m)
        a, b, c, d = c, d, a + fx, b + fy
        yield f"round 2, after Feistel step {j + 1}: its two new words", c, d


for n, (label, f, g) in enumerate(stages()):
    if n > max_stage:
        break
    tx, ty = rng.randrange(p), rng.randrange(p)
    f, g = f - tx, g - ty
    bez = int(f.total_degree()) * int(g.total_degree())
    t0 = time.time()
    r = f.resultant(g, "y")
    D = int(r.degrees()[0])
    rx = r  # univariate in x
    dist = D - int(rx.gcd(rx.derivative("x")).degrees()[0])
    print(f"{label}: deg f = {f.total_degree()}, deg g = {g.total_degree()}, "
          f"Bezout {bez}, D = {D} ({'= Bezout' if D == bez else f'{D / bez:.3f} of Bezout'}), "
          f"{dist} distinct ({time.time() - t0:.1f}s)", flush=True)
