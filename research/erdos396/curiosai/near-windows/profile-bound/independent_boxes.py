"""Independent box convolution for the eight-category one-site factorial moments.

Integer polynomials are packed in base 2^336. The optional GMP runtime only speeds
up integer multiplication. Python's built-in integers give the same certificate.
"""
from collections import Counter
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import factorial,prod
from pathlib import Path
import argparse,ctypes,ctypes.util,json

HERE=Path(__file__).resolve().parent
D=10**11
CHUNK=42
BITS=8*CHUNK
BASE=1<<BITS


def multiply_python(a,b,keep):return (a*b)% (1<<keep)


def faster_multiply():
    libname=ctypes.util.find_library('gmp')
    if not libname:return multiply_python
    lib=ctypes.CDLL(libname)
    class Z(ctypes.Structure):
        _fields_=[('alloc',ctypes.c_int),('size',ctypes.c_int),('limbs',ctypes.c_void_p)]
    ptr=ctypes.POINTER(Z);size=ctypes.c_size_t;integer=ctypes.c_int;void=ctypes.c_void_p
    def fn(name,types,restype=None):
        f=getattr(lib,'__gmpz_'+name);f.argtypes=types;f.restype=restype;return f
    init=fn('init',[ptr]);clear=fn('clear',[ptr]);imp=fn('import',[ptr,size,integer,size,integer,size,void]);exp=fn('export',[void,ctypes.POINTER(size),integer,size,integer,size,ptr],void)
    mul=fn('mul',[ptr,ptr,ptr]);cut=fn('fdiv_r_2exp',[ptr,ptr,ctypes.c_ulong]);ref=ctypes.byref
    def multiplication(a,b,keep):
        za=Z();zb=Z();zc=Z()
        for z in [za,zb,zc]:init(ref(z))
        try:
            for z,v in [(za,a),(zb,b)]:
                data=v.to_bytes((v.bit_length()+7)//8,'little');imp(ref(z),len(data),-1,1,0,0,data)
            mul(ref(zc),ref(za),ref(zb));cut(ref(zc),ref(zc),keep)
            buf=ctypes.create_string_buffer((keep+7)//8+1);count=size();exp(buf,ref(count),-1,1,0,0,ref(zc))
            return int.from_bytes(buf.raw[:count.value],'little')
        finally:
            for z in [za,zb,zc]:clear(ref(z))
    assert multiplication(3**116,5**97,251)==multiply_python(3**116,5**97,251)
    return multiplication


def run(n,up,mul):
    lows=[F(1,9),F(1,4),F(1,4),F(1,3),F(1,3),F(1,2),F(2,3),F(3,4)]
    highs=[F(1,4),F(1,3),F(1,3),F(1,2),F(1,2),F(2,3),F(3,4),F(1)]
    single=[];starts=[]
    for j,(lo,hi) in enumerate(zip(lows,highs)):
        assert (lo*n).denominator==(hi*n).denominator==1
        a,b=int(n*lo),int(n*hi);start=a+(not up);starts.append(start);atoms=[]
        for k in range(a+1,b+1):
            # Sample inside this cell only for the constant dyadic weight.
            carry_failure=F(1,2**(int(F(2*n,2*k-1))-1));w=1-carry_failure if j in [2,4] else carry_failure
            size=D*w/(k-1 if up else k);atoms.append(-((-size.numerator)//size.denominator) if up else size.numerator//size.denominator)
        assert sum(atoms)<2*D
        single.append(int.from_bytes(b''.join(i.to_bytes(CHUNK,'little') for i in atoms),'little'))
    # The product of the coefficient sums bounds each coefficient and their sum.
    assert (2*D)**8 < BASE-1
    zeros=(0,)*8;prev={zeros:1};values={zeros:F(1)}
    for depth in range(1,9):
        now={}
        for r in prev:
            first=max((i for i,w in enumerate(r) if w),default=0)
            for j in range(first,8):
                t=list(r);t[j]+=1;t=tuple(t)
                if sum(k*v for k,v in zip(t,lows))>=1:continue
                length=n-sum(k*v for k,v in zip(t,starts))+1
                if length<=0:now[t]=0
                else:now[t]=mul(prev[r],single[j],BITS*length)
                mass=now[t]%(BASE-1)
                values[t]=F(mass, D**depth*prod(factorial(i) for i in t))
        prev=now
    return values

if __name__=='__main__':
    ps=argparse.ArgumentParser();ps.add_argument('--grid',type=int,default=50400);ps.add_argument('--python-only',action='store_true');a=ps.parse_args();assert a.grid%2520==0
    backend=multiply_python if a.python_only else faster_multiply();lo=run(a.grid,False,backend);hi=run(a.grid,True,backend)
    s=10**14;rows=[]
    for r in sorted(lo,key=lambda x:(sum(x),x)):
        assert lo[r]<=hi[r];rows.append({'r':r,'lo':int(lo[r]*s),'hi':-((-hi[r]*s).__floor__())})
    assert len(rows)==128
    normal=json.loads((HERE/'moments-252000.json').read_text());assert all(v['r']==list(q['r']) and v['lo']<=q['hi'] and q['lo']<=v['hi'] for v,q in zip(normal['moments'],rows))
    (HERE/f'moments-{a.grid}.json').write_text(json.dumps({'grid':a.grid,'scale':s,'moments':rows},separators=(',',':'))+'\n');print('independent boxes',a.grid,len(rows),'max interval width',max(v['hi']-v['lo'] for v in rows)/s,flush=True)
