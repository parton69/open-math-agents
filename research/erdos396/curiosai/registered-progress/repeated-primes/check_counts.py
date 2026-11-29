#!/usr/bin/env python3
"""Check finite arithmetic and numerically inspect the normalized saddle integral."""

from fractions import Fraction
from itertools import product
from math import comb, exp, floor, log, pi, sqrt


def check_rational_constants() -> None:
    assert Fraction(9, 8) ** 6 >= 2
    assert Fraction(16, 15) ** 6 <= 2
    assert 6 * Fraction(16, 15) ** 3 + 2 < 10


def check_digit_words() -> None:
    for base in (3, 5, 7, 11):
        middle = (base - 1) // 2
        for depth in range(1, 5):
            counts = [0] * (depth + 1)
            for digits in product(range(base), repeat=depth):
                if middle in digits:
                    continue
                carry = 0
                carry_count = 0
                for digit in digits:
                    carry = (2 * digit + carry) // base
                    carry_count += carry
                high_count = sum(digit > middle for digit in digits)
                assert carry_count == high_count
                counts[high_count] += 1
            assert counts == [comb(depth, k) * middle**depth for k in range(depth + 1)]


def normalized_integral(saddle: float, threshold: int, weight: int) -> float:
    alpha = log(2)
    c = threshold - 1
    k = threshold * weight - 1
    log_y = c * saddle**2 / alpha
    width = sqrt(saddle / c)
    lo, hi = saddle - 4 * width, saddle + 4 * width
    phase_breaks = sorted(
        log_y / j for j in range(floor(log_y / hi) + 1, floor(log_y / lo) + 1)
    )
    borders = [lo, *phase_breaks, hi]
    integral = 0.0
    for left, right in zip(borders, borders[1:]):
        step = (right - left) / 64
        for j in range(64):
            u = left + (j + 0.5) * step
            phase = log_y / u - floor(log_y / u)
            integral += (saddle / u) ** (k + 1) * exp(-c * (u - saddle) ** 2 / u) * 2**phase * step
    return integral * alpha / (sqrt(pi) * width)


if __name__ == "__main__":
    check_rational_constants()
    check_digit_words()
    print("Exact checks passed for the rational inequalities and digit words.")
    print("saddle    a=2, b=1    a=3, b=2")
    for saddle in (25, 100, 400, 1600, 6400):
        simple = normalized_integral(saddle, 2, 1)
        weighted = normalized_integral(saddle, 3, 2)
        print(f"{saddle:6d}    {simple:.8f}    {weighted:.8f}")
