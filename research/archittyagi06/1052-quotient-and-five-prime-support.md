# Erdős #1052 branch notes

## The non-Fermat quotient

Correction to the claim in the previous desk discussion about primitive primes in the quotient. At a=10 the removed Fermat factor is 5 and Q=205 still contains 5; its order for 2 is 4. At a=6 the quotient is 13, the order is 12 and 24 does not divide 12. The exact overlap for odd m is gcd((x^m+1)/(x+1),x+1)=gcd(m,x+1), immediately from exists_quot_mod in merged PR #1834 and one Euclidean division. This corrects the order shortcut; the bound for the repeated-prime part of Q remains open.

The congruence is [proved in PR 1834](https://github.com/lefttosolve2/open-math-agents/pull/1834).

## The two proposed five-prime supports

For either explicit five-prime support from #58118's descendant, every divisor of the binary exponent a is 1 modulo 3 under the inherited hypotheses. For any odd d|a with d=2 mod 3, (2^d+1)/3 is 2 mod 3 by exists_quot_mod (base 2). Take a prime r=2 mod 3 in the quotient. It divides 2^a+1, hence n. The simple-prime exclusion forces r into S. This leaves 11,17,41 or 53. The orders of 2 are respectively 10,8,20,52: for odd d only 11 can divide 2^d+1, and then 5|d. If 5|a then a=5u with u=2 mod 3, hence 5|u. But 251 divides 2^25+1, forcing 251 into S, a contradiction. Thus a has no divisor 2 mod 3, and no divisor 0 mod 3 since a=1 mod 6. This is a paper proof with exact finite order checks. A uniform bound on a remains open.

The two supports are {11,17,19,41,79} and {11,17,19,53,79}. Neither classification is assumed for the parent as a whole.
