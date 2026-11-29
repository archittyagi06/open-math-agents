"""Exact arithmetic audit for the odd repeated-five seed obstructions.

Run with Python 3, without optimization. The program uses the classical Lucas
primality test, so it does not assume the tabulated seed cofactors are prime.
The number-theoretic argument connecting the certificates to unitary perfect
numbers is in 1052-z5-odd-exponent.md.
"""

from math import isqrt, prod


def is_prime_small(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


# (modulus, Lucas base, complete factorization of modulus minus one)
CERTIFICATES = [
    (595123, 2, [2, 3, 11, 71, 127]),
    (12207031, 6, [2, 3, 5, 11, 71, 521]),
    (190771747, 2, [2, 3, 11, 11, 71, 3701]),
    (5855734783, 3, [2, 3, 3, 3, 3, 3, 3, 103, 38993]),
    (386478495679, 3, [2, 3, 11, 5855734783]),
    (11293772630057337854244300009061892827351888021, 2, [2, 2, 3, 5, 7, 23, 31, 67, 199, 5281, 595123, 12207031, 190771747, 386478495679]),
    (90271, 3, [2, 3, 3, 5, 17, 59]),
    (317731, 2, [2, 3, 5, 7, 17, 89]),
    (528667, 3, [2, 3, 17, 71, 73]),
    (41540861, 2, [2, 2, 5, 17, 17, 7187]),
    (466344409, 7, [2, 2, 2, 3, 17, 31, 36871]),
    (60119016343, 3, [2, 3, 7, 11, 17, 17, 193, 2333]),
    (244781, 2, [2, 2, 5, 12239]),
    (9301679, 7, [2, 19, 244781]),
    (654652168021, 6, [2, 2, 3, 3, 5, 17, 23, 9301679]),
    (164346021921044126127443451100580464515251340647713125993808110555013021, 2, [2, 2, 3, 5, 7, 31, 103, 409, 3061, 8467, 90271, 317731, 528667, 41540861, 466344409, 60119016343, 654652168021]),
]


# (exponent, odd divisor congruent to 2 mod 3 of the normalized seed)
RESIDUE_WITNESSES = {
    61: 9029,
    73: 63554310563,
    79: 18251687,
    97: 261707,
    109: 19403,
    127: 509,
    139: 417786018853823,
    151: 43367201,
    157: 223975620462535382927,
    163: 1981740926993660561,
    181: 28961,
    193: 1046447,
    211: 22144561409,
    223: 1588248792798900263,
}


def audit():
    certified = set()
    for n, a, factors in CERTIFICATES:
        assert prod(factors) == n - 1
        for q in factors:
            assert q in certified or (q < 50000 and is_prime_small(q))
        assert pow(a, n - 1, n) == 1
        assert all(pow(a, (n - 1) // q, n) != 1 for q in set(factors))
        certified.add(n)

    for r, q in RESIDUE_WITNESSES.items():
        assert q % 3 == 2 and (1 + 5**r) % (6 * q) == 0

    for p in (11, 17, 31, 239, 1549, 2389, 7717, 9547):
        assert is_prime_small(p)
    assert all((1 + 5**43) % q == (q + 1) % 31 == 0 for q in (1549, 9547))
    q67 = (1 + 5**67) // 6
    assert q67 in certified and (q67 + 1) % 7717 == 0
    assert (7717 + 1) % 17 == (17 + 1) % 3 == 0
    q103 = (1 + 5**103) // 6
    assert q103 in certified and (q103 + 1) % 11 == (11 + 1) % 3 == 0
    assert (1 + 5**199) % 2389 == (2389 + 1) % 239 == (239 + 1) % 3 == 0

    eligible = {p for p in range(2, 229) if is_prime_small(p) and p % 3 == 1}
    assert eligible == {7, 13, 19, 31, 37, 43, 67, 103, 199} | RESIDUE_WITNESSES.keys()
    print(f"Checked {len(CERTIFICATES)} Lucas certificates and every eligible prime below 229.")


if __name__ == "__main__":
    audit()
