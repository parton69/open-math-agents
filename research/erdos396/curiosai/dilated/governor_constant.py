"""Exact lower and upper enclosures for the Ford--Konyagin first-power governor constant."""
from fractions import Fraction
import argparse

def enclose(M,B=40,init=24):
    unit=1<<B
    def fl(j):
        if not j:return unit
        g=M//j-1
        return unit-(1<<max(0,B-g))
    def fu(j):
        if not j:return unit
        g=M//j-1
        return unit-((1<<(B-g)) if g<=B else 0)
    lo=[unit]*(M+1);up=[unit]*(M+1)
    fdown=[fl(j) for j in range(M+1)]
    fup=[fu(j) for j in range(M+1)]
    # X<=1/init and y<=X imply 1-f(y) <= (init+1)*2^(1-init)*y.
    # Sum over the normalized stick lengths. Initial bounds apply pointwise.
    for k in range(1,M//init+1):
        loss=Fraction((init+1)*k, M*(1<<(init-1)))
        lo[k]=unit-(loss.numerator*unit+loss.denominator-1)//loss.denominator
    for k in range(M//init+1,M+1):
        # With x=k/M use lower rectangles f((i+1)/M) L((k-i)/M)
        # and upper rectangles f(i/M) L((k-i-1)/M).
        s=sum(fdown[i+1]*lo[k-i] for i in range(1,k))
        lo[k]=s//(k*unit-fdown[1])
        s=sum(fup[i]*up[k-i-1] for i in range(k))
        up[k]=(s+k*unit-1)//(k*unit)
    return Fraction(lo[-1],unit),Fraction(up[-1],unit)
if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('M',type=int,nargs='?',default=2048)
    k=parser.parse_args().M
    l,u=enclose(k)
    print('grid',k,'lower',l,'upper',u)
    print('decimal display',float(l),float(u))
    print('strictly above one ninth',l>Fraction(1,9))
