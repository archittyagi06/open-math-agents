# Erdős #396: a prime-power smooth family on the matching progression

Balog–Wooley's CRT/cyclotomic construction for simultaneous smooth polynomial values extends to control whole prime powers in descending blocks. The following argument is informal. It is an adaptation, with no claim of priority, of Lemma 2.2 of Balog–Wooley, https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf.

Fix a window length h, a modulus M, and ε>0. There are infinitely many endpoints n≡−1 mod M such that for every i=0,…,h−1 and every prime p, the largest power of p dividing n−i is ≤ n^ε.

Choose pairwise coprime squarefree γ_1,…,γ_h made of disjoint sets of primes, with φ(γ_i)/γ_i<ε/2. This follows by divergence of the prime reciprocal sum, using a fresh finite set of primes for each i. Put D=∏γ_i. For each prime ℓ≤h choose a nonnegative exponent a_ℓ, at least max_i v_ℓ(i), with a_ℓ≡v_ℓ(i) mod γ_i for each i. Let A=∏ℓ^a_ℓ and write A/i=C_i^γ_i, which is an integer perfect power by the exponent conditions. Take t arbitrarily large through multiples of M⋅D⋅h! and n=A t^D−1. Then n−(i−1)=i(z_i^γ_i−1), where z_i=C_i t^(D/γ_i).

If p divides iγ_i, then p divides t and z_i, and the full p-power in n−(i−1) is just the one in i, bounded independently of t. Otherwise, p can divide at most one evaluated cyclotomic factor Φ_d(z_i), d|γ_i, because X^γ_i−1 is squarefree over F_p. Thus the entire p-power divides that one factor. From its roots on the unit circle and φ(d)≤φ(γ_i),
  p^v ≤ |Φ_d(z_i)| ≤ (z_i+1)^φ(γ_i) = O(n^(φ(γ_i)/γ_i)) = o(n^ε).
The thresholds can all be made uniform in p, since there are only finitely many i and d. Taking M to be the favorable small-prime modulus from ShiftTransfer.lean gives the exact simultaneous single-endpoint formulation and ensures the necessary prime-power size restriction p^(2v)≤2n at every large prime.

This does not force the required carries. The constructed family lies on a thin polynomial image, and estimates for the density of failures among all n cannot simply be applied to it. Each cyclotomic factor can also be much larger than the free parameter t, so an argument that counts lifts of t modulo each prime's square does not cover every resulting prime. The credible next input is a carry estimate specifically for these cyclotomic values, or for a sufficiently rich variant of the smooth-family construction.
