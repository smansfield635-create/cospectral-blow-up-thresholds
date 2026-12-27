"""Checks the statements about the 41-vertex graphs G_0 and H_0. Python 3, exact arithmetic, no packages."""
from fractions import Fraction as F
G6 = ("h?~vfbu}fr}mKHWEwAs`RBo{NBw]Fg]FsN{EB~AV_Fe]?^_??AG??@C???S???A_?G_I??P"
      "?S??P@O??G_gBKrG_?XeXC?HeXd??RKqI?@zn~y??\\~~t??v^~|??Ez~}g?@???NEWo")
f1 = [-8, -22, 4, 1]; f2 = [20, -22, -1, 1]            # constant term first
n = ord(G6[0]) - 63
bits = [(ord(c) - 63) >> (5 - i) & 1 for c in G6[1:] for i in range(6)]
A = [[0] * n for _ in range(n)]; t = 0
for j in range(n):
    for i in range(j): A[i][j] = A[j][i] = bits[t]; t += 1
dot = lambda x, y: sum(a * b for a, b in zip(x, y))
mul = lambda M, N: [[dot(r, c) for c in zip(*N)] for r in M]
app = lambda M, v: [dot(r, v) for r in M]
def ok(name, cond): print("ok  " if cond else "FAIL", name); assert cond
ok("41 vertices, 298 edges", n == 41 and sum(map(sum, A)) == 596)
# the rule for H_0
r1, r2, c1, c2, X = (set(range(a, b)) for a, b in ((0, 4), (4, 8), (8, 12), (12, 16), (16, 24)))
flip = lambda i, j: any((i in P and j in Q) or (j in P and i in Q) for P, Q in ((r1, c1), (r2, c2), (r1 | r2 | c1 | c2, X)))
B = [[A[i][j] ^ flip(i, j) for j in range(n)] for i in range(n)]
ok("160 pairs changed, H_0 has 298 edges", sum(flip(i, j) for i in range(n) for j in range(i)) == 160 and sum(map(sum, B)) == 596)
u = [1] * 4 + [-1] * 4 + [0] * 33; s = [0] * 8 + [1] * 4 + [-1] * 4 + [0] * 25
R4 = [[4 * (i == j) - u[i] * u[j] - s[i] * s[j] for j in range(n)] for i in range(n)]     # 4R
ok("R^T A R is the adjacency matrix of H_0", mul(mul(R4, A), R4) == [[16 * b for b in r] for r in B])
ok("R 1 = 1", all(sum(r) == 4 for r in R4))
# same data: equal diagonals of all powers
P, Q, same = A, B, True
for _ in range(n):
    same &= all(P[i][i] == Q[i][i] for i in range(n)); P, Q = mul(P, A), mul(Q, B)
ok("equal diagonal entries of the powers 1 to 41 (same data)", same)
def rank(M, p):
    M = [[x % p for x in r] for r in M]; r = 0
    for c in range(len(M[0])):
        k = next((i for i in range(r, len(M)) if M[i][c]), None)
        if k is None: continue
        M[r], M[k] = M[k], M[r]; q = pow(M[r][c], -1, p); M[r] = [x * q % p for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]: q = M[i][c]; M[i] = [(x - q * y) % p for x, y in zip(M[i], M[r])]
        r += 1
    return r
for nm, M in (("G_0", A), ("H_0", B)):
    v = [1] * n; W = []
    for _ in range(n): W.append(v); v = app(M, v)
    ok(nm + " controllable (walk matrix has rank 41 modulo a prime)", rank(W, 2**61 - 1) == n)
def projection(v):
    K = [[F(x) for x in v]]
    for _ in range(2): K.append(app(A, K[-1]))
    O = []
    for k in K:                                          # Gram-Schmidt
        for o in O: c = dot(k, o) / dot(o, o); k = [x - c * y for x, y in zip(k, o)]
        O.append(k)
    return K, [[sum(o[i] * o[j] / dot(o, o) for o in O) for j in range(n)] for i in range(n)]
def value(f, v):
    w = [0] * n
    for c in reversed(f): w = [a + c * b for a, b in zip(app(A, w), v)]
    return w
K1, E1 = projection(u); K2, E2 = projection(s)
ok("f1(A) u = 0 and f2(A) s = 0", not any(value(f1, u)) and not any(value(f2, s)))
ok("vectors of K1 are multiples of u on 0-7, of K2 multiples of s on 8-15",
   all(k[i] * v[j] == k[j] * v[i] for K, v, U in ((K1, u, r1 | r2), (K2, s, c1 | c2)) for k in K for i in U for j in U))
ok("K1 and K2 orthogonal", not any(dot(a, b) for a in K1 for b in K2))
E3 = [[(i == j) - E1[i][j] - E2[i][j] for j in range(n)] for i in range(n)]
for nm, E in (("E1", E1), ("E2", E2), ("E3", E3)):
    print("     diagonal of", nm, ":", " ".join(str(E[i][i]) for i in range(n)))
    AE = mul(A, E); near = lambda i, j: i != j and (E[i][j] != 0 or A[i][j] - 2 * AE[i][j] not in (0, 1, -1))
    frac = {i for i in range(n) if E[i][i] not in (0, 1)}
    d1 = {j for j in range(n) if near(0, j)} | {0}; d2 = d1 | {j for j in range(n) if any(near(i, j) for i in d1)}
    ok("no diagonal entry of " + nm + " is 1/2; fractional vertices within distance 2 of vertex 0",
       all(E[i][i] != F(1, 2) for i in range(n)) and 0 in frac and frac <= d2)
