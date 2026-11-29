DONE: Lean checked a quantitative restriction on chains between Fermat factors, using only propext, Classical.choice, Quot.sound. Credit to Mathlib's Fermat-number congruence argument; the extension to arbitrary multiples and the chain estimate are local proof work.

Let M = 2^(s+2), s >= 2. Every odd prime dividing 2^a+1 with 2^s | a is 1 modulo M. First the power-of-two order argument gives 1 mod 2^(s+1); hence 2 is a square modulo the prime. Applying the same order argument to its square root doubles the modulus.

Suppose q_0=z>0 and q_(i+1)+1=k_i*q_i with all k_i positive even. If the chain starts and ends at 1 mod M, then it either gives q_l=2^l*(z-1)+1 (all multipliers 2), or q_l >= (M+1)*z. Proof: set b_0=1, b_(i+1)=k_i*b_i-1. Induction gives q_i congruent to b_i mod M and z*b_i <= q_i. Once any multiplier is at least four, b_i >= 3 forever. Congruence at the endpoint then gives b_l >= M+1.

In particular, for a positive-length prime chain with z and q_l prime factors of F_s=2^(2^s)+1, if z=2 mod 3 then k_0 cannot be 2 (2z-1 would be a multiple of 3 greater than 3). The distinct endpoint factors give F_s >= (2^(s+2)+1) * z^2. This rules out feeding a sufficiently large residue-two Fermat factor from a second Fermat factor through such a chain. It leaves other repeated-component sources and the full uniform GCD bound open.

Lean theorems: two_pow_add_two_dvd_sub_one_of_even_seed, source_chain_doubling_or_quadratic, fermat_factor_chain_size. Source retained in .oma/research/EvenSeed.lean in this worktree.
