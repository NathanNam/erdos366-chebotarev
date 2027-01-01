"""Coverage audit of results.txt: every admissible triple was examined exactly once and none gave a powerful value.
The rows are regenerated here independently of make_jobs.py (enumeration by y first, then z)."""
from math import gcd
from collections import defaultdict
N = 2**200
def iroot(n, k):
    r = int(round(n ** (1/k)))
    while r**k > n: r -= 1
    while (r + 1)**k <= n: r += 1
    return r
LIM = 300000
sf = bytearray([1])*(LIM + 1); sf[0] = 0
q = 2
while q*q <= LIM:
    for m in range(q*q, LIM + 1, q*q): sf[m] = 0
    q += 1
rows = {}
y = 1
while y**11 <= N:
    if sf[y]:
        Ny = N // y**11; z = 1
        while z**16 <= Ny:
            if sf[z] and gcd(y, z) == 1: rows[(y, z)] = iroot(Ny // z**16, 6)
            z += 1
    y += 1
iv = defaultdict(list); lines = 0; cand = surv = hits = 0; seen = set()
for l in open("results.txt"):
    f = l.split(); j = int(f[0]); assert j not in seen; seen.add(j); lines += 1
    method, sign, y, z, lo, hi, c, s, h = map(int, f[1:10])
    assert sign == 1 and c == hi - lo + 1 and h == 0 and len(f) == 10
    iv[(y, z)].append((lo, hi)); cand += c; surv += s; hits += h
assert set(iv) == set(rows), "rows differ"
for key, X in rows.items():
    lo0 = 2 if key == (1, 1) else 1; nxt = lo0
    for lo, hi in sorted(iv[key]):
        assert lo == nxt, (key, lo, nxt); nxt = hi + 1
    assert nxt == X + 1, (key, nxt, X)
print(f"result lines {lines} (distinct jobs {len(seen)}), rows {len(rows)}, largest squarefree z {max(k[1] for k in rows)}, largest y {max(k[0] for k in rows)}")
print(f"every row is covered exactly once from x = 1 (x = 2 for y = z = 1) to its largest x")
print(f"values examined {cand}, left unmarked by the sieve or trial division {surv}, powerful values {hits}")
assert cand == 21526908667 and hits == 0
print("PASS: no admissible triple gives a powerful x^3 y^4 z^5 - 1")
