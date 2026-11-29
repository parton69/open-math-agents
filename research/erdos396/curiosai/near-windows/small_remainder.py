"""Exact base-2 exponent comparisons for the explicit smooth-neighbor example."""

u, v, k = 2**19, 2**25, 4096


def power_two_log(z):
    assert z > 0 and z & (z - 1) == 0
    return z.bit_length() - 1


def dickman_negative_log_bound(z):
    return 2 * z * (1 + power_two_log(z))


def bad_negative_log_bound(z):
    return z - 2 - power_two_log(z)


assert bad_negative_log_bound(v) >= dickman_negative_log_bound(u) + 2
assert k * bad_negative_log_bound(u) >= dickman_negative_log_bound(v) + 2
assert 128 * (k - 1) < u
print("lower density >= 2^-", 1 + dickman_negative_log_bound(u) + dickman_negative_log_bound(v), sep="")
print(f"all terms smooth to n^(1/{u})")
print(f"endpoint fully paid; product deficit <= n^({k - 1}/{u}) < n^(1/128)")
