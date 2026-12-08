"""Coefficient lists for the polynomial steps, checked by substitution.
Centred values: u = ctr x, v = ctr y; F1 = u^2 - v^2 + u + m, F2 = 2 s u v + v + m (s = sign product).
Every claimed polynomial must vanish identically once the relations are used to eliminate."""
import sympy as sp
m = sp.Symbol('m'); u, v, t = sp.symbols('u v t')
s1, s2, s3 = sp.symbols('s1 s2 s3')
def F1(uu, vv): return uu**2 - vv**2 + uu + m
def F2(uu, vv, s): return 2*s*uu*vv + vv + m
def red(e):   # reduce with s^2 = 1
    e = sp.expand(e)
    for s in (s1, s2, s3):
        e = sp.expand(e.subs(s**4, 1).subs(s**3, s).subs(s**2, 1))
    return e
def coeffs(poly, var, deg):
    P = sp.Poly(red(poly), var)
    cs = [sp.factor(P.coeff_monomial(var**i)) for i in range(deg + 1)]
    return cs
out = {}
# RCf: knowns A = X k, B = Y k, v = ctr Y(k+1) (Y1 = v + m), Y3 = Y(k+3); unknown u = ctr X(k+1)
A, B, Y3 = sp.symbols('A B Y3')
Y1 = v + m
X2 = A + F1(u, v); Y2 = B + F2(u, v, s1)
cX2 = X2 - m; cY2 = Y2 - m
expr = Y1 + F2(cX2, cY2, s2) - (Y2 - Y2) + Y2 - Y3    # Y3 = Y1 + F2(z2): F2 uses ctr values: 2 s2 cX2 cY2 + Y2
expr = Y1 + 2*s2*cX2*cY2 + Y2 - Y3
out['RCf'] = coeffs(expr, u, 3)
# RCb: knowns A = X(k+3), B = Y(k+3), v = ctr Y(k+2) (Y2 = v + m), Y0 = Y k; unknown u = ctr X(k+2)
Y0 = sp.Symbol('Y0'); Y2b = v + m
X1 = A - F1(u, v); Y1b = B - F2(u, v, s1)
expr = Y0 + 2*s2*(X1 - m)*(Y1b - m) + Y1b - Y2b          # Y(k+2) = Y k + F2(z(k+1))
out['RCb'] = coeffs(expr, u, 3)
# CQf: knowns A = X k, u = ctr X(k+1), w = ctr Y(k+2) (Y2 = w + m), Y3; unknown v = ctr Y(k+1)
w = sp.Symbol('w')
X2c = A + F1(u, v) - m
expr = (v + m) + 2*s2*X2c*w + (w + m) - Y3                  # Y3 = Y1 + F2(z2)
out['CQf'] = coeffs(expr, v, 2)
# preX: knowns A = X k, B = Y k, C = X(k+2), D = Y(k+2); unknown u = ctr X(k+1), v free
C, D = sp.symbols('C D')
w1 = C - A; w2 = D - B
quart = (u**2 + u + m - w1)*(2*s1*u + 1)**2 - (w2 - m)**2
out['preX'] = coeffs(quart, u, 4)
# check: on solutions of F1(u,v) = w1, F2(u,v,s1) = w2 the quartic vanishes
vsol = (w2 - m)/(2*s1*u + 1)
chk = sp.simplify(red(quart.subs(v, vsol)) - 0)
# substitute F1 constraint: u^2 - v^2 + u + m = w1 means w1 = ...; verify symbolic: quart = (2su+1)^2 (u^2+u+m-w1) - (w2-m)^2
# with w1 = F1(u, vsol), w2 fixed
chk = sp.simplify(red(quart.subs(C, A + F1(u, vsol))))
print("preX check (should be 0):", chk)
# NQb1: knowns A = X(k+3), B = Y(k+3), v1 = ctr Y(k+1) (Y1 = v1 + m), Y0 = Y k; unknowns u, v = ctr X(k+2), ctr Y(k+2)
v1 = sp.Symbol('v1')
Y1n = v1 + m
X1n = A - F1(u, v)        # X(k+1)
E1 = F2(u, v, s1) - (B - Y1n)                              # Y(k+3) = Y(k+1) + F2(z): F2 = B - Y1
E2 = Y0 + 2*s2*(X1n - m)*v1 + Y1n - (v + m)                 # Y(k+2) = Y k + F2(z(k+1))
# eliminate v: from E1, v*(2 s1 u + 1) = B - Y1 - m =: c1
c1 = B - Y1n - m
Bq = 2*s2*v1
# E2 rearranged: v + Bq*(u^2+u-v^2) - K2 = 0 ?
K2 = sp.expand(E2 + v + Bq*(u**2 + u - v**2))
print("K2 free of u, v:", not (K2.has(u) or K2.has(v)))
wq = 2*s1*u + 1
quart = Bq*(u**2 + u)*wq**2 - Bq*c1**2 + c1*wq - K2*wq**2
out['NQb1'] = coeffs(quart, u, 4)
G = sp.groebner([sp.expand(F2(u, v, s1) - (B - Y1n)), sp.expand(E2), s1**2 - 1, s2**2 - 1],
                 v, u, A, B, Y0, v1, m, s1, s2, order='lex')
print("NQb1 in ideal:", G.reduce(sp.expand(quart))[1] == 0)
# NQb2: unknown v given u: E2 as polynomial in v
out['NQb2'] = coeffs(-(E2), v, 2)
# YNY: knowns Y1 (=y_0), v2 = ctr Y2, v4 = ctr Y4, Y5; unknown t = ctr Y3; signs s1 (z2: X2,Y2), s2 (z3), s3 (z4)
Yo, Y5 = sp.symbols('Yo Y5'); v2, v4 = sp.symbols('v2 v4')
Y2y = v2 + m; Y3y = t + m; Y4y = v4 + m
c3 = Y4y - Y2y - m
poly = (2*s3*v2*t**2*(Y5 - Y4y - m - t) - 2*s1*v4*t**2*(t + m - Yo - Y2y)
        - v2*v4*((c3 - t)**2 + 2*s2*t*(c3 - t)) + 4*v2*v4*t**2*(t**2 - m))
out['YNY'] = coeffs(poly, t, 4)
# verify YNY: take a solution: choose u3 with t(2 s2 u3 + 1) = c3, u2, u4 from (i),(iii), require (iv)
u2, u3, u4 = sp.symbols('u2 u3 u4')
rels = [2*s1*v2*u2 - (Y3y - Yo - Y2y), t*(2*s2*u3 + 1) - c3, 2*s3*v4*u4 - (Y5 - Y3y - Y4y),
        u4 - u2 - (u3**2 + u3 - t**2 + m)]
G = sp.groebner([red(r) for r in rels] + [s1**2 - 1, s2**2 - 1, s3**2 - 1], u4, u2, u3, Yo, Y5, v2, v4, t, m, s1, s2, s3, order='lex')
print("YNY in ideal:", G.reduce(sp.expand(poly))[1] == 0)
for k, cs in out.items():
    print(k)
    for i, c in enumerate(cs): print(f"  c{i} =", c)
