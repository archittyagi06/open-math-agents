"""Bounded deterministic Montgomery ECM stage-one exploration."""
from math import gcd, lcm
import sys

def search(n, bound, curves):
    bits = bin(lcm(*range(1, bound + 1)))[3:]
    for sigma in range(6, 6 + curves):
        u, v = sigma*sigma - 5, 4*sigma
        denominator = 16*u**3*v
        g = gcd(denominator, n)
        if 1 < g < n:
            return g, sigma
        if g != 1:
            continue
        a24 = pow(v-u, 3, n)*(3*u+v)*pow(denominator, -1, n) % n
        x, z = u**3 % n, v**3 % n

        def double(x, z):
            aa, bb = (x+z)**2 % n, (x-z)**2 % n
            c = aa-bb
            return aa*bb % n, c*(bb+a24*c) % n

        def add(x1, z1, x2, z2):
            a = (x1+z1)*(x2-z2) % n
            b = (x1-z1)*(x2+z2) % n
            return z*(a+b)**2 % n, x*(a-b)**2 % n

        x1,z1 = x,z
        x2,z2 = double(x,z)
        for bit in bits:
            xx,zz = add(x1,z1,x2,z2)
            if bit == '0':
                x1,z1 = double(x1,z1)
                x2,z2 = xx,zz
            else:
                x2,z2 = double(x2,z2)
                x1,z1 = xx,zz
        g = gcd(z1,n)
        if 1 < g < n:
            return g, sigma
    return None

if __name__ == '__main__':
    bound, curves = map(int, sys.argv[1:])
    for level in (9,10):
        n = (17**(2**level)+1)//2
        print(level, bound, curves, search(n, bound, curves), flush=True)
