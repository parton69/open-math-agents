"""Exact rational replays of the adjacent-pair lower-density certificate."""

from fractions import Fraction as Q
from math import comb, floor, ceil


UNIT = 10**30
V = 11


def convex_dickman(mesh):
    """Scaled nodal bounds using midpoint/trapezoid quadrature and convexity."""
    assert mesh % 2 == 0
    lower = [UNIT] * (mesh + 1)
    upper = lower.copy()
    for i in range(mesh + 1, V * mesh + 1):
        mids = range(i - mesh + 1, i, 2)
        midpoint_sum = 2 * sum(lower[j] for j in mids)
        divisor = i
        if mesh in mids:
            # The one panel crossing u=1 is constant on its left half.
            # Bound the right half by the value at its right endpoint.
            midpoint_sum -= lower[mesh]
            if i == mesh + 1:
                # The right endpoint is unknown and moves to the left side.
                divisor -= 1
            else:
                midpoint_sum += lower[mesh + 1]
        trapezoid_sum = upper[i - mesh] + 2 * sum(upper[i - mesh + 1 : i])
        lower.append(midpoint_sum // divisor)
        upper.append((trapezoid_sum + 2 * i - 2) // (2 * i - 1))
    return lower, upper


def log_bounds(a, b):
    """Bound log(b/a) with three terms of the integrated geometric series."""
    assert 0 < a < b
    z = (b - a) / (b + a)
    left = 2 * (z + z**3 / 3 + z**5 / 5)
    return left, left + 2 * z**7 / (1 - z*z)


def density_bound(tag_start, mesh):
    lower, upper = convex_dickman(mesh)
    tag_end = Q(1, 12)
    assert Q(1, 13) < tag_start < tag_end
    assert 2 * tag_end + Q(1, 3) == Q(1, 2)
    assert 4 * tag_end + Q(1, V) < 1
    assert all(comb(k, 2) <= 3 + 3 * comb(k, 4) for k in range(13))

    def density_upper(x):
        t = mesh * x
        j = floor(t)
        if t == j:
            return Q(upper[j], UNIT)
        return ((j + 1 - t) * upper[j] + (t - j) * upper[j + 1]) / UNIT

    def smooth_at(x):
        t = mesh * x
        j = ceil(t)
        if t == j:
            return Q(lower[j], UNIT)
        # Convexity bounds the graph from below by the line through the
        # two grid points to the right. Its second coefficient is negative.
        return ((1+j-t) * lower[j] - (j-t) * upper[j + 1]) / UNIT

    log_lo, log_hi = log_bounds(tag_start, tag_end)
    last = 21
    tail = Q(2, last * 2**last)
    medium = tail
    anchor = tail * density_upper(V * (1 - Q(1, last + 1)))
    for j in range(3, last + 1):
        a, b = Q(1, j + 1), Q(1, j)
        mass = log_bounds(a, b)[1] / 2**(j - 1)
        medium += mass
        if j >= V:
            # With x = exp(t), rho(V*(1-exp(t))) is convex in t:
            # rho(V*(1-x)) is convex and nondecreasing in x.
            # Thus the logarithmic trapezoid bounds the integrand's mass.
            anchor += mass * (density_upper(V * (1 - a)) +
                              density_upper(V * (1 - b))) / 2

    lower_smooth = smooth_at(3 * (1 - 2 * tag_start))
    lower_rho = Q(lower[V * mesh], UNIT)
    upper_rho = Q(upper[V * mesh], UNIT)
    margin = lower_smooth - medium - Q(2, 2**11)
    signed = lower_rho * margin - anchor
    assert margin >= 0 and signed >= 0
    bound = (log_lo**2 / 2 * signed - upper_rho * log_hi**4 / 8) / 3
    return bound, (lower_rho, upper_rho, lower_smooth, log_lo, log_hi, medium, anchor)


def run(tag_start, mesh):
    bound, constants = density_bound(tag_start, mesh)
    assert bound > Q(1111007473570249, 10**34) > Q(1, 2**63)
    print(f"Tag interval ({tag_start}, 1/12], mesh 1/{mesh}")
    for name, value in zip(
        ("rho(11) lower", "rho(11) upper", "smooth lower", "tag log lower",
         "tag log upper", "medium upper", "anchor upper"), constants,
    ):
        print(f"{name:14s} between {floor(value*10**35)} and {ceil(value*10**35)} times 10^(-35)")
    print(f"Certified density >= {floor(bound*10**35)} / 10^35 > 2^(-63)")


if __name__ == "__main__":
    run(Q(81, 1000), 160)
    run(Q(13, 160), 80)
