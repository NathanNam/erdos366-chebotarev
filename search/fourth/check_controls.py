"""Checks on the control runs of scan366.
1. Sieve and trial division must agree, job by job, on the number of values, the number left unmarked
   and the list of powerful values.
2. x^3 + 1: the sieve must find x = 2 and x = 23.
3. Small synthetic rows: the list of x with k x^3 -+ 1 powerful must equal the list obtained from
   full factorizations by sympy (a third, unrelated implementation)."""
from sympy import factorint
import sys
jobs = [l.split() for l in open("controls.txt")]
out = {}
for l in open("controls_out.txt"):
    f = l.split(); out[int(f[0])] = f
assert len(out) == len(jobs), (len(out), len(jobs))
pairs = {}
for i, j in enumerate(jobs):
    key = tuple(j[1:7])
    pairs.setdefault(key, {})[int(j[0])] = out[i][7:]
agree = 0; hits_total = 0
for key, v in pairs.items():
    if len(v) == 2:
        assert v[0] == v[1], (key, v)
        agree += 1; hits_total += int(v[0][2])
print(f"1. sieve = trial division on {agree} job pairs (values, unmarked, powerful list); "
      f"{sum(int(v[0][0]) for v in pairs.values() if len(v) == 2)} values of x, "
      f"{sum(int(v[0][1]) for v in pairs.values() if len(v) == 2)} unmarked, {hits_total} powerful values")
real = [(key, v) for key, v in pairs.items() if len(v) == 2 and key[0] == '1' and key[1] != '0']
print(f"   of these, {len(real)} pairs are rows or pieces of rows of the real domain, with "
      f"{sum(int(v[0][0]) for k, v in real)} values, {sum(int(v[0][1]) for k, v in real)} unmarked, {sum(int(v[0][2]) for k, v in real)} powerful")
for i, j in enumerate(jobs):
    if j[1] == '-1' and j[2] == '1' and j[4] == '1':
        o = out[i]; print(f"2. x^3 + 1, method {j[0]}, x <= {j[6]}: {o[9]} powerful values at x = {' '.join(o[10:])}")
        assert o[10:12] == ['2', '23']
def powerful(n): return all(e >= 2 for e in factorint(n).values())
n3 = 0; pos = 0
for i, j in enumerate(jobs):
    if j[2] == '0':
        k, sign, lo, hi = int(j[4]), int(j[1]), int(j[5]), int(j[6])
        ref = [x for x in range(lo, hi + 1) if powerful(k*x**3 - sign)]
        got = [int(x) for x in out[i][10:]]
        assert int(out[i][9]) == len(ref) and got == ref[:8], (j, out[i], ref)
        n3 += 1; pos += len(ref)
print(f"3. {n3} synthetic jobs agree with sympy factorizations: {pos} powerful values in the two methods together "
      f"({pos//2} distinct), for k = 1..60, x <= 2000, both signs")
