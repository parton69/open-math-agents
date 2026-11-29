"""Finite marked prime-size alphabets, with exact arm lengths in sixtieths or fractions."""
from fractions import Fraction as F


def configuration(name):
    profiles={
        'base': ([F(1,4),F(1,3),F(1,2)],[F(1,2),F(2,3),F(3,4),F(1)]),
        'middle': ([F(1,4),F(1,3),F(5,12),F(1,2)],[F(1,2),F(7,12),F(2,3),F(3,4),F(1)]),
        'lower': ([F(1,5),F(1,4),F(1,3),F(1,2)],[F(1,2),F(2,3),F(3,4),F(4,5),F(1)]),
        'both': ([F(1,5),F(1,4),F(1,3),F(5,12),F(1,2)],[F(1,2),F(7,12),F(2,3),F(3,4),F(4,5),F(1)]),
        'high': ([F(1,4),F(1,3),F(3,8),F(5,12),F(11,24),F(1,2)],[F(1,2),F(13,24),F(7,12),F(5,8),F(2,3),F(3,4),F(1)]),
    }
    mid,giant=profiles[name]; specs=[(F(1,9),mid[0],True,None)]
    for i,(a,b) in enumerate(zip(mid,mid[1:])):
        specs.extend([(a,b,True,i),(a,b,False,i)])
    for i,(a,b) in enumerate(zip(giant,giant[1:]),len(mid)-1):specs.append((a,b,True,i))
    bands=[]
    for a,b,failed,u in specs:
        intervals=[]
        for k in range(1,9):
            lo=max(F(1,k+1),a);hi=min(F(1,k),b)
            if lo<hi:
                w=128//2**(k-1);intervals.append((lo,hi,w if failed else 128-w))
        bands.append(intervals)
    return specs,bands
