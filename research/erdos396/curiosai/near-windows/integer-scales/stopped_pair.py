"""Outward rational bounds for an adaptively stopped conditional pair count."""

from fractions import Fraction


def ceil_ratio(numerator, denominator):
    return -(-numerator // denominator)


def ceil_fraction(value):
    return ceil_ratio(value.numerator, value.denominator)


def cost_upper(u, grid=1024, band_end=65):
    """Pair cost; normalized prime sizes run from zero to one."""
    scale = 2**144
    c_grid = u * grid // 2
    assert 2 * c_grid == u * grid

    # K(k/grid) is decreasing. Left-endpoint sums majorize the recurrence.
    kernel = [scale] * grid
    window = grid * scale
    for k in range(grid, c_grid + 1):
        new = ceil_ratio(window, c_grid + k)
        kernel.append(new)
        window += new - kernel[k - grid]

    # Upper masses of the cells ((i-1)/grid,i/grid], using log(b/a)<=b/a-1.
    masses = [0] * (grid + 1)
    for j in range(u, band_end + 1):
        lower = Fraction(u, j + 1)
        upper = Fraction(u, j)
        first = int(lower * grid) + 1
        last = ceil_fraction(upper * grid)
        for i in range(first, last + 1):
            a = max(lower, Fraction(i - 1, grid))
            b = min(upper, Fraction(i, grid))
            if a < b:
                bound = (b / a - 1) * scale / 2 ** (j - 1)
                masses[i] += ceil_fraction(bound)

    tail_cell = ceil_fraction(Fraction(u * grid, band_end + 1))
    tail = Fraction(2, (band_end + 1) * 2**band_end)
    masses[tail_cell] += ceil_fraction(scale * tail)
    active = [(i, mass) for i, mass in enumerate(masses) if mass]
    total = 0
    for i, left in active:
        for j, right in active:
            total += left * right * kernel[c_grid - i - j]
    return Fraction(total, 2 * scale**3)


def dickman_lower(parameters, grid=8192):
    scale = 2**1024
    values = [scale] * (grid + 1)
    window = (grid - 1) * scale
    for i in range(grid + 1, max(parameters) * grid + 1):
        value = window // (i - 1)
        values.append(value)
        window += value - values[i - grid + 1]
    return tuple(Fraction(values[u * grid], scale) for u in parameters)


if __name__ == "__main__":
    u, v = 11, 55
    cost = cost_upper(u)
    rho_u, rho_v = dickman_lower([u, v])
    first_row = Fraction(v + 1, 2 ** (v - 1))
    gap = rho_u - cost - first_row
    lower = rho_v * gap
    assert gap > 0
    exponent = 0
    while Fraction(1, 2**exponent) > lower:
        exponent += 1
    print("rho(11) lower %.15g; two-bad cost upper %.15g" % (rho_u, cost))
    print("first-row exception upper %.15g; conditional gap lower %.15g" % (first_row, gap))
    print("rho(55) lower %.15g; base density lower %.15g" % (rho_v, lower))
    print("base density greater than 2^(-%d)" % exponent)
