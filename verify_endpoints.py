"""Exact-arithmetic certificate for the sharp positivity endpoints.

Requires Python 3.10+; standard library only. The certificate verifies the
finite part and the comparison of the analytic tail estimate with the finite
maximum. It uses, but does not re-prove, Eq. (35) of arXiv:2610.27084v1.
"""
from fractions import Fraction as Q
from math import factorial
import csv
from pathlib import Path

# Bounds valid by the alternating series and integral comparison.
def atan_interval(q, n):
    s = sum((Q((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(n)), Q(0))
    t = s + Q((-1)**n, (2*n+1)*q**(2*n+1))
    return min(s, t), max(s, t)

def const(x): return Q(x), Q(x)
def add(a,b): return a[0]+b[0], a[1]+b[1]
def sub(a,b): return a[0]-b[1], a[1]-b[0]
def mul(a,b):
    p = [x*y for x in a for y in b]
    return min(p), max(p)
def div(a,b):
    assert not b[0] <= 0 <= b[1]
    return mul(a,(1/b[1],1/b[0]))

def constants():
    pi = sub(mul(const(16), atan_interval(5,24)),
             mul(const(4), atan_interval(239,12)))
    pi2 = mul(pi,pi)
    z2, z4 = div(pi2,const(6)), div(mul(pi2,pi2),const(90))
    K, M = 10000, 10**24
    s = sum(M//k**3 for k in range(1,K+1))
    z3 = Q(s,M)+Q(1,2*(K+1)**2), Q(s+K,M)+Q(1,2*K*K)
    A11 = sub(const(Q(29,24)),z3)
    A12 = sub(div(z3,const(8)),const(Q(2077,13824)))
    W0 = mul(const(Q(7,4)),z4)
    W1 = sub(sub(const(Q(85,24)),z2),W0)
    W2 = sub(add(mul(const(Q(5,32)),z2),mul(const(Q(7,32)),z4)),
             const(Q(204779,414720)))
    lam = div(sub(A12,div(mul(W2,z3),W0)),
              sub(A11,div(mul(W1,z3),W0)))
    kap = div(sub(mul(lam,W1),W2),W0)
    assert W0[0] > 1 and W2[1] < Q(1,1000)
    assert 0 < lam[0] <= lam[1] < Q(3,1000)
    assert kap[0] > 0
    return lam, kap, W0, W2

def residue(N, gamma):
    """Monomial coefficients in x=1+2u/N (in ascending degree)."""
    if N<2*gamma+1:
        return [Q(0)]
    a=[1]
    for k in range(gamma+1,N-gamma):
        b=[0]*(len(a)+1)
        for j,c in enumerate(a):
            b[j] += (2*k-N)*c
            b[j+1] += N*c
        a=b
    denom=2**(N-2*gamma-1)*factorial(N+gamma)
    return [Q(c,denom) for c in a]

def projection(p,l,D):
    """Gegenbauer coefficient divided by a common positive normalization."""
    out, moment = Q(0), Q(1)
    for j,k in enumerate(range(l,len(p),2)):
        out += p[k]*Q(factorial(k),factorial(2*j))*moment
        moment *= Q(2*j+1,2*l+D-1+2*j)
    return out

def tail(N):
    return Q(65536*N*N,(N*N-1)*(N*N-4)*(N-3)*(N-4))

def decimal_bound(x, upper=False, digits=10):
    scale=10**digits
    value=x*scale
    n=(value.numerator+value.denominator-1)//value.denominator if upper else value.numerator//value.denominator
    return f"{n//scale}.{n%scale:0{digits}d}"

def main():
    lam,kap,W0,W2=constants()
    expected = {
        4:(Q(11,114),Q(1,133),56,Q(1,656)),
        5:(Q(28,197),Q(64,4137),47,Q(2,763)),
        6:(Q(7,33),Q(1,33),40,Q(1,224)),
        7:(Q(304,921),Q(128,2149),34,Q(2,259)),
        8:(Q(9,16),Q(1,8),28,Q(11,784)),
        9:(Q(68,57),Q(128,399),23,Q(1,35)),
        10:(Q(22,3),Q(33,14),14,Q(715,7092)),
    }
    # Exact arithmetic produces every active ratio and tests the inequality.
    rows=[]
    print("D, a_D, b_D, I endpoint, II endpoint interval, cutoff, runner-up")
    for D,(a0,b0,C,runner) in expected.items():
        p0,p1,p2=[residue(5,g) for g in (0,1,2)]
        d=projection(p0,0,D)
        a,b=projection(p1,0,D)/d,projection(p2,0,D)/d
        assert (a,b)==(a0,b0)
        lower=b-Q(3,1000)*a
        assert lower>0
        assert tail(C+1)<lower
        assert 1-b**-1*W2[1]/W0[0]>0
        other=Q(0)
        for N in range(5,C+1):
            p0,p2=residue(N,0),residue(N,2)
            for l in range((N-1)%2,N-4,2):
                x,y=projection(p0,l,D),projection(p2,l,D)
                assert x>0 and y>=0
                r=y/x
                rows.append([D,N,l,r.numerator,r.denominator])
                if (N,l)!=(5,0):
                    assert r<lower
                    other=max(other,r)
        assert other==runner
        den=add(kap,sub(const(b),mul(lam,const(a))))
        assert den[0]>0
        endpoint=div(const(1),den)
        # Decimal output is informational; all assertions above are rational.
        print(D,a,b,1/b, f"[{decimal_bound(endpoint[0])}, {decimal_bound(endpoint[1], upper=True)}]",C,other,sep=", ")
    assert len(rows)==2054
    with Path(__file__).with_name("finite_ratios.csv").open("w",newline="") as f:
        w=csv.writer(f);w.writerow(["D","N","ell","ratio_numerator","ratio_denominator"]);w.writerows(rows)
    print("PASS: 2054 exact ratios, all seven finite gaps, seven tail gaps and constant bounds.")

if __name__=="__main__":
    main()
