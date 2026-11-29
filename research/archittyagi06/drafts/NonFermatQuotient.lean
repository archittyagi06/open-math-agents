import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace NonFermatQuotient

/-- The odd-shell congruence is the merged reduction's exists_quot_mod. -/
theorem odd_quotient_gcd (x m : ℕ) (hm : Odd m) :
    Nat.gcd (x+1) ((x^m+1)/(x+1)) = Nat.gcd (x+1) m := by
  obtain ⟨Q, hQ, hmod⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z := x) hm
  have eq : (x^m+1)/(x+1) = Q := by
    rw [add_comm (x^m) 1, hQ, Nat.mul_div_cancel_left _ (by omega : 0 < x+1)]
  rw [eq, Nat.gcd_rec (x+1) Q, Nat.gcd_rec (x+1) m, hmod]

theorem fermat_prime_survives :
    (2^10+1)/(2^2+1) = 205 ∧ Nat.gcd (2^2+1) 205 = 5 := by decide

theorem primitive_prime_congruence :
    (2^6+1)/(2^2+1) = 13 ∧
    (∀ k : Fin 12, 0 < k.val → 2^k.val % 13 ≠ 1) ∧
    2^12 % 13 = 1 ∧ ¬ (24:ℕ) ∣ 13-1 := by decide

#print axioms odd_quotient_gcd
end NonFermatQuotient
