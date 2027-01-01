"""Job lists for scan366.c.  Exact integer arithmetic throughout.
jobs.txt      the whole domain of Weighted93.Predecessors200, once
controls.txt  cross-checks of the two methods and positive controls
Line format: method sign y z k lo hi L   (method 0 sieve, 1 direct; sign 1 means k x^3 - 1, sign -1 means k x^3 + 1)."""
from math import gcd
N = 2**200
T = 100                 # rows with fewer than T values of x are done by trial division
CH = 1 << 27            # longer rows are cut into pieces of at most CH values of x
def iroot(n, k):
    r = int(round(n ** (1/k)))
    while r**k > n: r -= 1
    while (r + 1)**k <= n: r += 1
    return r
LIM = 300000
assert LIM**11 > N
sf = bytearray([1])*(LIM + 1); sf[0] = 0
q = 2
while q*q <= LIM:
    for m in range(q*q, LIM + 1, q*q): sf[m] = 0
    q += 1
rows = []
z = 1
while z**16 <= N:
    if sf[z]:
        Nz = N // z**16; y = 1
        while y**11 <= Nz:
            if sf[y] and gcd(y, z) == 1:
                X = iroot(Nz // y**11, 6)
                assert X >= 1 and X**6 * y**11 * z**16 <= N < (X + 1)**6 * y**11 * z**16
                rows.append((y, z, X))
            y += 1
    z += 1
def Lof(k, hi):
    L = iroot(k*hi**3 + 1, 5)
    assert (L + 1)**5 > k*hi**3 + 1 and L < 2**20 and k*hi**3 + 1 < 2**100
    return L
jobs = []; total = 0
for y, z, X in rows:
    k = y**4 * z**5; lo = 2 if k == 1 else 1
    if X < lo: continue
    L = Lof(k, X); total += X - lo + 1
    if X < T: jobs.append((1, 1, y, z, k, lo, X, L))
    else:
        a = lo
        while a <= X:
            b = min(X, a + CH - 1); jobs.append((0, 1, y, z, k, a, b, L)); a = b + 1
jobs.sort(key=lambda j: -(j[6] - j[5]))
with open("jobs.txt", "w") as f:
    for j in jobs: f.write(" ".join(map(str, j)) + "\n")
print("rows", len(rows), " jobs", len(jobs), " values of x in all jobs", total,
      " sieve jobs", sum(1 for j in jobs if j[0] == 0), " direct jobs", sum(1 for j in jobs if j[0] == 1))
assert total == 21526908667 and sum(j[6] - j[5] + 1 for j in jobs) == total

# ---- controls
ctl = []
def both(sign, y, z, k, lo, hi):
    L = Lof(k, hi)
    for m in (0, 1): ctl.append((m, sign, y, z, k, lo, hi, L))
# (a) whole rows of moderate length, both methods
mid = [r for r in rows if 100 <= r[2] <= 20000]
for y, z, X in mid[::97]: both(1, y, z, y**4*z**5, 1, X)
# (b) pieces of the five longest rows, both methods: the start, the end, and two windows inside
big = sorted(rows, key=lambda r: -r[2])[:5]
for y, z, X in big:
    k = y**4*z**5
    both(1, y, z, k, 2 if k == 1 else 1, 12000)
    both(1, y, z, k, X - 5999, X)
    both(1, y, z, k, X//3, X//3 + 2999)
    both(1, y, z, k, (X//7)*5, (X//7)*5 + 2999)
# (c) positive control: x^3 + 1, where 2^3 + 1 = 9 and 23^3 + 1 = 12168 = 2^3 3^2 13^2 are powerful
ctl.append((0, -1, 1, 1, 1, 1, 30000000, Lof(1, 30000000)))
ctl.append((1, -1, 1, 1, 1, 1, 60000, Lof(1, 60000)))
# (d) small synthetic rows, both signs, both methods; compared with factorizations by sympy in check_controls.py
for k in range(1, 61):
    for sign in (1, -1):
        both(sign, 0, 0, k, 2 if (k == 1 and sign == 1) else 1, 2000)
with open("controls.txt", "w") as f:
    for j in ctl: f.write(" ".join(map(str, j)) + "\n")
print("control jobs", len(ctl), " of which whole rows", len(mid[::97]))
