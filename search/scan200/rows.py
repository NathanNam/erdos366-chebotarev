"""All positive rows for x^6 y^11 z^16 <= 2^200, yz squarefree."""
from math import gcd, isqrt
import sys

def root(n, k):
    lo, hi = 0, 1 << ((n.bit_length()+k-1)//k)
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**k <= n: lo=mid
        else: hi=mid
    if not lo**k <= n < (lo+1)**k: raise ArithmeticError
    return lo

def rows(bits=200):
    W = 1 << bits
    ymax = root(W,11)
    sf = bytearray([1])*(ymax+1)
    for d in range(2,isqrt(ymax)+1):
        for j in range(d*d,ymax+1,d*d):
            sf[j] = 0
    for z in range(1,root(W,16)+1):
        if not sf[z]: continue
        bound=W//z**16
        for y in range(1,root(bound,11)+1):
            if not sf[y] or gcd(y,z)!=1: continue
            yield y, z, root(bound//y**11,6)

if __name__=='__main__':
    bits = int(sys.argv[1]) if len(sys.argv)>1 else 200
    if not 1 <= bits <= 200: raise ValueError
    for row in rows(bits): print(*row)
