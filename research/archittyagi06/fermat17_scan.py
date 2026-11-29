"""Search p < LIMIT with p prime and p | 17^(2^level)+1."""
import sys

def is_prime(n):
    if n % 2 == 0:
        return n == 2
    k = n - 1
    e = (k & -k).bit_length() - 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, k >> e, n)
        if x in (1, k):
            continue
        for _ in range(e - 1):
            x = x*x % n
            if x == k:
                break
        else:
            return False
    return n > 1

limit = int(sys.argv[1])
for level in (9, 10):
    stride = 2 ** (level + 1)
    print('level', level, 'bound', limit, flush=True)
    for p in range(stride + 1, limit, stride):
        if pow(17, 2 ** level, p) == p - 1 and is_prime(p):
            print(p, 'mod 3', p % 3, flush=True)
