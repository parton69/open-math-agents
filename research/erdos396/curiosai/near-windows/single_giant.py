"""An exact lower bound for two consecutive factors with at most one giant obstruction."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

m=run_path(str(Path(__file__).with_name("certify.py")))
floor_units=m["floor_units"]
log_interval=m["log_interval"]
mass=m["mass"]
triple_upper=m["triple_upper"]


def top_with_giant_lower(grid):
    assert grid%6==0
    # Integrand log(2(1-alpha))/alpha is decreasing.
    return floor_units(sum(log_interval(2*(1-F(i,grid)))[0] / i
                           for i in range(grid//3+1,grid//2+1)))



if __name__=="__main__":
    third=triple_upper(600)
    mu_lo,mu_hi=mass(F(1,2),1)
    giant_lo,giant_hi=log_interval(F(2))
    top=top_with_giant_lower(1200)
    both_clean=1-2*mu_hi+mu_lo**2-2*third+(mu_lo**2-5*third)/4
    regained=(giant_lo-F(1,2))*top
    lower=floor_units(both_clean-giant_hi**2+regained)
    print("giant plus one upper-medium factor lower",top,float(top))
    print("both medium-clean lower",float(floor_units(both_clean)))
    print("already medium-bad double giants lower",float(floor_units(regained)))
    print("both medium-clean with at most one giant lower",lower,float(lower))
    assert lower>F(9,1000)
