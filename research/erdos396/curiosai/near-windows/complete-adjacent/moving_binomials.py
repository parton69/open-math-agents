"""Integer checks for the uniform binomial rectangle."""

from fractions import Fraction


gamma = Fraction(1, 10000)
assert Fraction(1, 8) - Fraction(2, 27) > Fraction(1, 20)
assert (6 - 5) * 20 >= 8
assert (1 - 2 * gamma - Fraction(3, 4)) * 4999 >= 2 + 2 * gamma
error = Fraction(640, 4999) * Fraction(19, 20)**1249
assert error < Fraction(1, 2**90)
assert Fraction(1, 2**78) - error > Fraction(1, 2**79)
print(f"Two-row rectangle exception below {float(error):.14g}")
