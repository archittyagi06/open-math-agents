import OMAStatements.S_mo_123122

-- Problem: Rational-polynomial norm characterization
-- Upstream: formal-conjectures statements/mo-123122.lean:0 (declaration OMA.S_mo_123122.main)
-- Credit: @archittyagi06 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial

namespace OMA.P_mo_123122

private lemma coeff_comp_X_sq (p : ℚ[X]) (n : ℕ) :
    (p.comp (X ^ 2)).coeff (2 * n) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp [add_comp, ihp, ihq]
  | monomial k c =>
    rw [monomial_comp, ← pow_mul, coeff_C_mul, coeff_X_pow, coeff_monomial]
    by_cases h : k = n
    · subst h; simp
    · have h2 : 2 * n ≠ 2 * k := by omega
      simp [h, h2]

private lemma comp_X_sq_injective {p q : ℚ[X]}
    (h : p.comp (X ^ 2) = q.comp (X ^ 2)) : p = q := by
  ext n
  rw [← coeff_comp_X_sq p n, ← coeff_comp_X_sq q n, h]

private lemma even_odd_decomp (g : ℚ[X]) :
    ∃ a b : ℚ[X], g = a.comp (X ^ 2) + X * b.comp (X ^ 2) := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rcases ihp with ⟨a₁, b₁, rfl⟩
    rcases ihq with ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    simp only [add_comp]
    ring
  | monomial k c =>
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨monomial m c, 0, ?_⟩
      rw [hm, zero_comp, mul_zero, add_zero, monomial_comp, ← pow_mul, ← C_mul_X_pow_eq_monomial]
      ring_nf
    · refine ⟨0, monomial m c, ?_⟩
      rw [hm, zero_comp, zero_add, monomial_comp, ← pow_mul, ← C_mul_X_pow_eq_monomial]
      ring_nf

private lemma comp_X_sq_comp_neg_X (p : ℚ[X]) :
    (p.comp (X ^ 2)).comp (-X) = p.comp (X ^ 2) := by
  rw [comp_assoc, pow_comp, X_comp, neg_sq]

end OMA.P_mo_123122

theorem OMA.solution : type_of% @OMA.S_mo_123122.main := by
  intro f
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨a, b, rfl⟩ := OMA.P_mo_123122.even_odd_decomp g
    refine ⟨a, b, OMA.P_mo_123122.comp_X_sq_injective ?_⟩
    rw [hg]
    simp only [add_comp, mul_comp, sub_comp, pow_comp, X_comp,
      OMA.P_mo_123122.comp_X_sq_comp_neg_X]
    ring
  · rintro ⟨a, b, rfl⟩
    refine ⟨a.comp (X ^ 2) + X * b.comp (X ^ 2), ?_⟩
    simp only [add_comp, mul_comp, sub_comp, pow_comp, X_comp,
      OMA.P_mo_123122.comp_X_sq_comp_neg_X]
    ring
