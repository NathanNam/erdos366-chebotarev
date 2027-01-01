"""Independent check of weighted row files for W=100."""
import sys
from functools import lru_cache
from math import gcd
if not __debug__:
    raise SystemExit("Enable assertions.")

@lru_cache(None)
def squarefree(n):
    d=2
    while d*d<=n:
        if n%d==0:
            n//=d
            if n%d==0:return False
        d+=1
    return True

def allowed(x,y,z):
    return x**6*y**11*z**16<=2**200

def verify(path):
    count=0
    seen=set()
    maxima=[0,0,0,0]
    with open(path) as f:
        for line in f:
            y,z,x=map(int,line.split())
            assert 0<y<2**19 and 0<z<2**13 and y*z<2**19 and 0<x<2**34
            assert allowed(x,y,z) and not allowed(x+1,y,z)
            assert squarefree(y) and squarefree(z) and gcd(y,z)==1
            assert (y,z) not in seen
            seen.add((y,z))
            count+=x
            k=y**4*z**5
            assert 1<=k<=k*x**3<=2**100
            maxima=list(map(max,maxima,[y,z,x,k]))
    original=len(seen)
    z=1
    while allowed(1,1,z):
        y=1
        while allowed(1,y,z):
            if squarefree(y) and squarefree(z) and gcd(y,z)==1:
                seen.remove((y,z))
            y+=1
        z+=1
    assert not seen
    print("Verified exact endpoints and coverage of",original,"rows with",count,"triples.")
    print("Maxima y, z, x, k",*maxima)
    print("Positive predecessors",count-1)

if __name__=="__main__":
    verify(sys.argv[1])
