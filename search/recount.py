"""Domain and job-count audit only. Does not test predecessors."""
from math import isqrt
from pathlib import Path
if not __debug__:
    raise SystemExit("Keep assertions enabled")
root = Path(__file__).resolve().parent
bound = 2**200
# Index by the squarefree product t = yz; t^11 <= y^11*z^16.
limit = 2**19
assert limit**11 > bound
# Smallest prime factor, used for squarefreeness and all factorizations yz = t.
factor = list(range(limit))
for p in range(2, isqrt(limit-1)+1):
    if factor[p] == p:
        for i in range(p*p,limit,p):
            if factor[i] == i:
                factor[i] = p

def divisors_of_squarefree(t):
    ds = [1]
    while t > 1:
        p = factor[t]
        t //= p
        if t % p == 0:
            return []
        ds.extend([p*d for d in ds])
    return ds

def cube_root(n):
    r = 0
    for b in reversed(range((n.bit_length()+2)//3)):
        a = r + (1<<b)
        if a**3 <= n:
            r = a
    return r

raw = rows = jobs1 = jobs2 = jobs3 = direct1 = direct2 = 0
maxima = [0]*4
for t in range(1, limit):
    if t**11 > bound:
        break
    for z in divisors_of_squarefree(t):
        y = t//z
        c = y**11*z**16
        if c > bound:
            continue
        x = cube_root(isqrt(bound//c))
        assert x**6 * c <= bound < (x+1)**6 * c
        k = y**4*z**5
        assert k*x**3 <= 2**100
        maxima = [max(i,j) for i,j in zip(maxima,[y,z,x,k])]
        raw += x
        rows += 1
        count = x - int(t==1)
        jobs1 += (x + 2**24-1)//2**24
        jobs2 += (count + 2**25-1)//2**25
        jobs3 += (count + 2**27-1)//2**27
        # The first traversal drops x=1 inside its first job, which is long.
        if t == 1:
            assert x > 2**24
        if (x % 2**24) <= 256:
            direct1 += x % 2**24
        if (count % 2**25) <= 256:
            direct2 += count % 2**25
positive = raw-1
coverage = (root/'scan200/coverage.log').read_text().splitlines()
assert coverage == [
    f'Verified exact endpoints and coverage of {rows} rows with {raw} triples.',
    'Maxima y, z, x, k '+' '.join(map(str,maxima)),
    f'Positive predecessors {positive}']
s1 = (root/'scan200/results.log').read_text().splitlines()
s2 = (root/'scan200/crosscheck.log').read_text().splitlines()
s3 = (root/'thirdscan/full.log').read_text().splitlines()
assert s1[0] == f'Rows {rows} triples {raw} alternate tasks {jobs1}'
assert s2[0] == f'Rows {rows} candidates {raw} jobs {jobs2}'
assert s3[0] == f'bits 200 threads 4 rows {rows} jobs {jobs3} expected {positive}'
assert s1[1].startswith(f'b=a-1 tested positive pairs {positive} direct {direct1} ')
assert s2[1].startswith(f'Orientation b=a-1 visited {positive} ')
assert s3[1].startswith(f'visited {positive} ')
print(*coverage,sep='\n')
print('Job counts in program order',jobs1,jobs2,jobs3)
print('Direct tests from job geometry in programs 1 and 2',direct1,direct2)
print('PASS. Domain and job counts only. No sieve or residual tests rerun.')
