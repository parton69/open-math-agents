"""Independent digit enumeration of the exceptional local tests for Erdős 727, k=2."""
from math import comb, log, sqrt

def valuation(x,p):
    e=0
    while x%p==0: x//=p;e+=1
    return e

def carries(x,p,incoming=0):
    count=0
    while x:
        x,d=divmod(x,p)
        incoming=int(2*d+incoming>=p);count+=incoming
    return count

def base_cost_counts(p,N,incoming):
    # The row vector is the number of words whose final carry is 0 or 1.
    a=[[0,0] for _ in range(N+1)];a[0][incoming]=1
    for n in range(N):
        for c in (0,1):
            for d in range(p):
                nxt=int(2*d+c>=p)
                if n+1+nxt<=N:a[n+1+nxt][nxt]+=a[n][c]
    return [sum(row) for row in a]

def legal_high_words(p,L,n):
    if n<0:return 0
    a0=base_cost_counts(p,L,0);a1=base_cost_counts(p,L,1)
    return int(n==0)+sum((a1 if 2*d+1>=p else a0)[n-1-int(2*d+1>=p)]
                         for d in range(p-1) if n>=1+int(2*d+1>=p))

def enumerate_local(p,L):
    total=deep=0
    for m in range(p**L):
        x=(m+1)*(m+2)
        e=valuation(x,p);v=carries(m,p)
        upper=valuation(4*(2*m+1)*(2*m+3),p)+v-e
        assert upper==carries(m+2,p)
        mismatch=(e<=upper and v<2*e)
        if m<45:assert v==valuation(comb(2*m,m),p)
        total+=mismatch
        if not mismatch or e<2:continue
        i=1 if (m+1)%p==0 else 2
        u=(m+i)//p**e;t=u-1;ell=L-e
        if ell<0:continue  # possible last endpoint m+i=p**L only with e=L; no deep mismatch there
        cost=ell+carries(t,p,1)
        if p==3:assert i==2 and cost==L
        else:assert cost in (L+i-3,L+i-2)
        deep+=1
    return total,deep

if __name__=='__main__':
    for p,limit in [(2,15),(3,9)]:
        for c in (0,1):
            seq=base_cost_counts(p,30,c)
            h,b=(1,1) if p==2 else (1,3)
            assert all(seq[n]==h*seq[n-1]+b*seq[n-2] for n in range(2,len(seq)))
        for L in range(5,limit+1):
            total,deep=enumerate_local(p,L)
            ns=[L-2,L-1,L-1,L] if p==2 else [L]
            predicted=sum(legal_high_words(p,L,n) for n in ns)
            assert predicted>=deep
            if L in (5,8,9,12,15):print('p',p,'L',L,'actual local mismatch',total,'deep',deep,'all weighted words',predicted)
        lam=(1+sqrt(5))/2 if p==2 else (1+sqrt(13))/2
        print('local growth exponent at',p,log(lam,p))
