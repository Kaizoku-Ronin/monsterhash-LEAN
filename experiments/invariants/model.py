"""MonsterHash v1.0's round at any Mersenne modulus p = 2^W - 1, for the invariant searches.

At W = 127 this is exactly v1.0: `check()` compares it with reference/monsterhash_v10.py
and reference/kat_v10.json.  At toy sizes, W = 3 (p = 7) and W = 5 (p = 31), the round
keeps every ingredient: the fold centred at m = (p - 1)/2, four Feistel steps, the
cross-mix with its constants and repaired XORs, and the two rotations.  The round keys
are v1.0's, reduced: the SL(2) entry t mod p (1 if that is 0, so the top-right entry
stays nonzero) and the shift s mod W.  The cross-mix constants are taken mod p as they
are: at p = 31, 744 = 24 * 31, and at p = 7, 168 = 24 * 7, so one XOR mask is 0 there.

`tables(W, names)` evaluates maps on all p^4 states with numpy, as permutation tables
indexed by ((a * p + b) * p + c) * p + d.
"""
import json
import os
import random
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
REF = os.path.join(HERE, '..', '..', 'reference')
sys.path.insert(0, REF)
import monsterhash_v10 as ref  # noqa: E402

XM = (196883, 744, 143, 168)   # the cross-mix constants


class Model:
    def __init__(self, W):
        self.W, self.P = W, (1 << W) - 1
        self.M = self.P // 2
        P = self.P
        self.xm = tuple(c % P for c in XM)
        self.keys = []
        for i in range(ref.R):
            rk = ref.round_key(i)
            u = (rk & 3) + 1
            t = (((rk >> 2) & 0xFFFF) + 1) % P or 1
            A = {1: (0, P - 1, 1, t), 2: (P - 1, P - t, 0, P - 1),
                 3: (0, 1, P - 1, P - t), 4: (1, t, 0, 1)}[u]
            self.keys.append((A, (((rk >> 18) % 118) + 5) % W))

    # ---- scalar round (Python integers)
    def ah(self, x):
        return x - self.M if x >= self.M else self.M - x

    def fold(self, x, y):
        hx, hy = self.ah(x), self.ah(y)
        return (hx * hx - hy * hy + x) % self.P, (2 * hx * hy + y) % self.P

    def xr(self, b, X):
        t = b ^ X
        return b if t == self.P else t

    def rotl(self, x, s):
        return ((x << s) | (x >> (self.W - s))) & self.P if s else x

    def sl2(self, s, A):
        P = self.P
        a, b, c, d = s
        return ((a * A[0] + b * A[2]) % P, (a * A[1] + b * A[3]) % P,
                (c * A[0] + d * A[2]) % P, (c * A[1] + d * A[3]) % P)

    def feistel(self, s):
        a, b, c, d = s
        fx, fy = self.fold(c, d)
        return c, d, (a + fx) % self.P, (b + fy) % self.P

    def cross_mix(self, s):
        P, (k1, k2, k3, k4) = self.P, self.xm
        a, b, c, d = s
        fx, fy = self.fold(b, d)
        a2 = (a + c * k1 + fx) % P
        b2 = self.xr(b, d * k2 % P)
        c2 = (c + a2 * k3 + fy) % P
        d2 = self.xr(d, b2 * k4 % P)
        return a2, b2, c2, d2

    def rotate(self, s, sh):
        a, b, c, d = s
        return self.rotl(a, sh), b, c, self.rotl(d, (self.W - sh) % self.W)

    def linear(self, s, i):
        """Round i's SL(2) step and rotation, without the Feistel steps and cross-mix."""
        A, sh = self.keys[i]
        return self.rotate(self.sl2(s, A), sh)

    def round(self, s, i):
        A, sh = self.keys[i]
        s = self.sl2(s, A)
        for _ in range(4):
            s = self.feistel(s)
        return self.rotate(self.cross_mix(s), sh)

    def permute(self, s):
        for i in range(len(self.keys)):
            s = self.round(s, i)
        return s

    def apply(self, name, s):
        """Maps by name: F1..F4 (Feistel steps), R0..R15 (rounds), PERM, XM, L0..L15."""
        if name[0] == 'F':
            for _ in range(int(name[1:])):
                s = self.feistel(s)
            return s
        if name == 'PERM':
            return self.permute(s)
        if name == 'XM':
            return self.cross_mix(s)
        if name[0] == 'L':
            return self.linear(s, int(name[1:]))
        return self.round(s, int(name[1:]))

    # ---- vectorized round (numpy int64, toy sizes only)
    def _ah(self, x):
        return np.where(x >= self.M, x - self.M, self.M - x)

    def _fold(self, x, y):
        hx, hy = self._ah(x), self._ah(y)
        return (hx * hx - hy * hy + x) % self.P, (2 * hx * hy + y) % self.P

    def _xr(self, b, X):
        t = np.bitwise_xor(b, X)
        return np.where(t == self.P, b, t)

    def _rotl(self, x, s):
        return ((x << s) | (x >> (self.W - s))) & self.P if s else x

    def _feistel(self, s):
        a, b, c, d = s
        fx, fy = self._fold(c, d)
        return c, d, (a + fx) % self.P, (b + fy) % self.P

    def _round(self, s, i):
        P, (k1, k2, k3, k4) = self.P, self.xm
        A, sh = self.keys[i]
        a, b, c, d = s
        s = ((a * A[0] + b * A[2]) % P, (a * A[1] + b * A[3]) % P,
             (c * A[0] + d * A[2]) % P, (c * A[1] + d * A[3]) % P)
        for _ in range(4):
            s = self._feistel(s)
        a, b, c, d = s
        fx, fy = self._fold(b, d)
        a2 = (a + c * k1 + fx) % P
        b2 = self._xr(b, d * k2 % P)
        c2 = (c + a2 * k3 + fy) % P
        d2 = self._xr(d, b2 * k4 % P)
        return self._rotl(a2, sh), b2, c2, self._rotl(d2, (self.W - sh) % self.W)

    def _apply(self, name, s):
        if name[0] == 'F':
            for _ in range(int(name[1:])):
                s = self._feistel(s)
            return s
        if name == 'PERM':
            for i in range(len(self.keys)):
                s = self._round(s, i)
            return s
        return self._round(s, int(name[1:]))

    def tables(self, names):
        P = self.P
        idx = np.arange(P ** 4, dtype=np.int64)
        s = (idx // P ** 3, (idx // P ** 2) % P, (idx // P) % P, idx % P)
        out = {}
        for name in names:
            a, b, c, d = self._apply(name, s)
            t = ((a * P + b) * P + c) * P + d
            assert np.array_equal(np.sort(t), idx), name + ' is not a permutation'
            out[name] = t.astype(np.uint32)
        return out


def check():
    """The W = 127 model is v1.0; the vectorized toy round matches the scalar one."""
    m = Model(127)
    kat = json.load(open(os.path.join(REF, 'kat_v10.json')))
    for v in kat['permutation']:
        got = m.permute(tuple(int(x, 16) for x in v['input']))
        assert got == tuple(int(x, 16) for x in v['output'])
    rng = random.Random(1)
    for i in range(ref.R):
        s = tuple(rng.randrange(m.P) for _ in range(4))
        assert m.round(s, i) == ref.round_fn(s, i)
    for W in (3, 5):
        t = Model(W)
        names = ['F1', 'F2', 'R0', 'R7', 'PERM']
        tab = t.tables(names)
        for _ in range(300):
            s = tuple(rng.randrange(t.P) for _ in range(4))
            i = ((s[0] * t.P + s[1]) * t.P + s[2]) * t.P + s[3]
            for name in names:
                y = t.apply(name, s)
                assert tab[name][i] == ((y[0] * t.P + y[1]) * t.P + y[2]) * t.P + y[3], name
    return True


if __name__ == '__main__':
    check()
    print('model OK: W = 127 reproduces kat_v10.json and the reference rounds;'
          ' toy tables match the scalar round')
    if len(sys.argv) == 3 and sys.argv[1] == 'tables':
        os.makedirs(sys.argv[2], exist_ok=True)
        # python3 model.py tables OUTDIR: write pP_NAME.bin for p = 7 and 31
        names = ['F1', 'F2', 'F3', 'F4'] + [f'R{i}' for i in range(16)] + ['PERM']
        for W in (3, 5):
            m = Model(W)
            for name, t in m.tables(names).items():
                t.tofile(os.path.join(sys.argv[2], f'p{m.P}_{name}.bin'))
        print('tables written to', sys.argv[2])
