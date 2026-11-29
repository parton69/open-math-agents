"""Exact constants for complete pairs at two distinct integer dilations."""

from fractions import Fraction


def marked_integral(probability, first=4, last=50):
    """Enclose sum_{j >= first} probability^(j-1) log(1+1/j)."""
    lower = upper = Fraction(0)
    for j in range(first, last + 1):
        y = Fraction(1, j)
        # The alternating sum with 18 terms is below the logarithm.
        log_lower = sum((-1) ** (k + 1) * y**k / k for k in range(1, 19))
        log_upper = log_lower + y**19 / 19
        weight = probability ** (j - 1)
        lower += weight * log_lower
        upper += weight * log_upper
    upper += probability**last / ((last + 1) * (1 - probability))
    return lower, upper


def dickman_lower(parameters, grid=4096):
    """Monotone right-endpoint quadrature for t rho(t) = int_{t-1}^t rho."""
    scale = 2**320
    values = [scale] * (grid + 1)
    running_sum = (grid - 1) * scale
    for k in range(grid + 1, max(parameters) * grid + 1):
        values.append(running_sum // (k - 1))
        running_sum += values[k] - values[k - grid + 1]
    return tuple(Fraction(values[k * grid], scale) for k in parameters)


def two_scale_cost(conditional_weight, mu, nu):
    return (mu - nu) ** 2 + conditional_weight * nu


mu_lower, mu_upper = marked_integral(Fraction(1, 2))
nu_lower, nu_upper = marked_integral(Fraction(1, 3))
dyadic_lower, dyadic_upper = marked_integral(Fraction(1, 4))
mean_large = mean_small = Fraction(1, 8)
variance_small = Fraction(1, 128)
weight = Fraction(7, 4) * mean_large + Fraction(49, 12) * (
    variance_small + (mean_small - Fraction(1, 14)) ** 2
)
assert weight > 2 * mu_upper and mu_lower > nu_upper > dyadic_upper
cost = two_scale_cost(weight, mu_upper, nu_upper)
dyadic_cost = two_scale_cost(weight, mu_upper, dyadic_upper)
v = 17
rho4, rhov = dickman_lower([4, v])
first_row_cost = Fraction(4 * (v + 1), 2**v)
gap = rho4 - cost - first_row_cost
union = rhov * gap
dyadic_union = rhov * (rho4 - dyadic_cost - first_row_cost)
assert gap > Fraction(1, 40000)
assert union > Fraction(1, 2**91)
assert dyadic_union > Fraction(1, 2**86)

print("cofactor weight", weight)
print("mu upper %.15g; nu(1/3) upper %.15g" % (mu_upper, nu_upper))
print("rho(4) lower %.15g; rho(17) lower %.15g" % (rho4, rhov))
print("two failed scales upper %.15g; first row upper %.15g" % (cost, first_row_cost))
print("conditional gap lower %.15g; union density lower %.15g" % (gap, union))
print("dyadic two failed scales upper %.15g; union lower %.15g" % (dyadic_cost, dyadic_union))
