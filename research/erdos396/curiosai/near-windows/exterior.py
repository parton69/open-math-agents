"""Exact bounds from the log-weighted simplex-exterior constraint."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

companion=run_path(str(Path(__file__).with_name("certify.py")))
ceil_units=companion["ceil_units"]
floor_units=companion["floor_units"]
log_interval=companion["log_interval"]
mass=companion["mass"]
triple_upper=companion["triple_upper"]


def exterior(grid):
    """Upper Darboux sum of integral log(1+w*x/(1-x))/x dx on (0,1/2)."""
    assert grid % 2 == 0
    upper = F()
    for i in range(1,grid//2+1):
        x=F(i,grid)
        j=grid//i
        weight=F(1,2**(j-1))
        # Rapid analytic estimate when tiny exponents would enlarge exact powers.
        if j>=55:
            value=weight/(1-x)
        else:
            value=log_interval(1+weight*x/(1-x))[1]/x
        upper += value/grid
    return ceil_units(upper)


if __name__=="__main__":
    ext=exterior(2400)
    lam_low,lam_hi=mass(F(1),1)
    log2=log_interval(F(2))[1]
    q=lam_low-log2*log2-2*ext
    third=triple_upper(600)
    variation=floor_units(q/2-3*third/2)
    print("simplex exterior upper",ext,float(ext))
    print("one half squared difference lower",float(floor_units(q)))
    print("positive variation lower",variation,float(variation))
    for h in range(2,8):
        lower=floor_units((variation-h*(lam_hi-1))/h**2)
        print(h,lower,float(lower))
    assert variation>6*(lam_hi-1)
