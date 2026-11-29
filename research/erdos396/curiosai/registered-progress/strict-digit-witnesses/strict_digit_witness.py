import argparse
import collections
import math
import subprocess


def carry_digits(endpoint, prime):
    count = 0
    while endpoint:
        endpoint, digit = divmod(endpoint, prime)
        count += digit > prime // 2
    return count


def witness(window_index, first, stop, block_size, modulus):
    for base_t in range(first, stop, block_size):
        values = [modulus * t - 1 for t in range(base_t, min(base_t + block_size, stop))]
        for shift in range(window_index + 1):
            factors = {}
            needed = []
            for endpoint in values:
                remainder = endpoint - shift
                for prime in range(2, 2 * window_index + 1):
                    while remainder % prime == 0:
                        remainder //= prime
                if remainder > 1:
                    needed.append((endpoint, remainder))
            if needed:
                result = subprocess.run(
                    ["factor"], input="\n".join(str(r) for _, r in needed), text=True,
                    capture_output=True, timeout=3, check=True,
                )
                for row, (endpoint, remainder) in zip(result.stdout.splitlines(), needed, strict=True):
                    factored, row_factors = row.split(":")
                    assert int(factored) == remainder
                    exponents = collections.Counter(map(int, row_factors.split()))
                    assert math.prod(p ** a for p, a in exponents.items()) == remainder
                    factors[endpoint] = exponents
            values = [
                endpoint for endpoint in values
                if all(p * p <= 2 * endpoint and e <= carry_digits(endpoint, p)
                       for p, e in factors.get(endpoint, {}).items())
            ]
            if not values:
                break
        if values:
            print(f"k={window_index} M={modulus} n={values[0]} t={(values[0] + 1) // modulus}")
            return values[0]
    return None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("k", type=int)
    parser.add_argument("stop", type=int)
    parser.add_argument("--start", type=int, default=1)
    parser.add_argument("--block", type=int, default=32)
    parser.add_argument("--modulus", type=int)
    args = parser.parse_args()
    modulus = args.modulus or math.factorial(2 * args.k) ** ((args.k + 1) ** 2)
    witness(args.k, args.start, args.stop, args.block, modulus)


if __name__ == "__main__":
    main()
