import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-- Once a prime divides the endpoint, a shift smaller than half the prime
leaves its central binomial valuation unchanged. -/
theorem centralBinom_factorization_shift_eq {p m d : ℕ}
    (hp : p.Prime) (hm : p ∣ m) (hd : 2 * d < p) :
    (m + d).centralBinom.factorization p = m.centralBinom.factorization p := by
  induction d with
  | zero => simp
  | succ j ih =>
    have hkeep := ih (by omega)
    have hden : ¬ p ∣ m + j + 1 := by
      intro h
      have hsum : p ∣ m + (j + 1) := by simpa only [Nat.add_assoc] using h
      have hv := Nat.le_of_dvd (by omega : 0 < j + 1) ((Nat.dvd_add_iff_right hm).mpr hsum)
      omega
    have hnum : ¬ p ∣ 2 * (2 * (m + j) + 1) := by
      intro h
      rcases hp.dvd_mul.mp h with htwo | hodd
      · have hv := Nat.le_of_dvd (by decide : 0 < 2) htwo
        omega
      · have hsum : p ∣ 2 * m + (2 * j + 1) := by
          convert hodd using 1 <;> omega
        have hv := Nat.le_of_dvd (by omega : 0 < 2 * j + 1)
          ((Nat.dvd_add_iff_right (hm.mul_left 2)).mpr hsum)
        omega
    have eq := congrArg (fun a : ℕ => a.factorization p) (Nat.succ_mul_centralBinom_succ (m + j))
    simp only [Nat.factorization_mul (show m+j+1 ≠ 0 by omega) (Nat.centralBinom_ne_zero _),
      Nat.factorization_mul (show 2*(2*(m+j)+1) ≠ 0 by positivity) (Nat.centralBinom_ne_zero _),
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hden,
      Nat.factorization_eq_zero_of_not_dvd hnum, zero_add] at eq
    simpa only [Nat.add_assoc] using eq.trans hkeep

theorem falling_factorization_eq_unique_shift {p n k i : ℕ}
    (hkn : k < n) (hi : i ≤ k) (hpk : k < p) (hpdiv : p ∣ n - i) :
    (n.descFactorial (k + 1)).factorization p = (n - i).factorization p := by
  classical
  have hne : ∀ j ∈ Finset.range (k + 1), n - j ≠ 0 := by
    intro j hj
    have := Finset.mem_range.mp hj
    omega
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_single i
  · intro j hj hji
    apply Nat.factorization_eq_zero_of_not_dvd
    have hjk := Finset.mem_range.mp hj
    intro h
    rcases lt_or_gt_of_ne hji with hjlt | hjgt
    · have hsum : p ∣ (n - i) + (i - j) := by simpa only [show n - i + (i - j) = n - j by omega] using h
      have hv := Nat.le_of_dvd (by omega : 0 < i - j) ((Nat.dvd_add_iff_right hpdiv).mpr hsum)
      omega
    · have hsum : p ∣ (n - j) + (j - i) := by simpa only [show n - j + (j - i) = n - i by omega] using hpdiv
      have hv := Nat.le_of_dvd (by omega : 0 < j - i) ((Nat.dvd_add_iff_right h).mpr hsum)
      omega
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

/-- When the small-prime inequalities hold, the descending-window problem
is equivalent to a consecutive run of single-endpoint divisibilities. -/
theorem falling_dvd_centralBinom_iff_consecutive_self {n k : ℕ} (hkn : k < n)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ 2 * k →
      (n.descFactorial (k + 1)).factorization p ≤ n.centralBinom.factorization p)
    (hsmallShift : ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ≤ 2 * k →
      (n - i).factorization p ≤ (n - i).centralBinom.factorization p) :
    n.descFactorial (k + 1) ∣ n.centralBinom ↔ ∀ i ≤ k, n - i ∣ (n - i).centralBinom := by
  have hdesc : n.descFactorial (k + 1) ≠ 0 := by
    rw [Nat.descFactorial_eq_prod_range]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have := Finset.mem_range.mp hj
    omega
  constructor
  · intro h i hi
    apply (Nat.factorization_prime_le_iff_dvd (by omega : n - i ≠ 0) (Nat.centralBinom_ne_zero _)).mp
    intro p hp
    by_cases hsp : p ≤ 2 * k
    · exact hsmallShift i hi p hp hsp
    by_cases hd : p ∣ n - i
    · have hval := (Nat.factorization_prime_le_iff_dvd hdesc (Nat.centralBinom_ne_zero _)).mpr h p hp
      rw [falling_factorization_eq_unique_shift hkn hi (by omega) hd] at hval
      have hshift := centralBinom_factorization_shift_eq hp hd (by omega : 2 * i < p)
      rw [show n - i + i = n by omega] at hshift
      rwa [hshift] at hval
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  · intro h
    apply (Nat.factorization_prime_le_iff_dvd hdesc (Nat.centralBinom_ne_zero _)).mp
    intro p hp
    by_cases hsp : p ≤ 2 * k
    · exact hsmall p hp hsp
    by_cases hpd : p ∣ n.descFactorial (k + 1)
    · have hpd' := hpd
      rw [Nat.descFactorial_eq_prod_range] at hpd'
      obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpd'
      have hil : i ≤ k := by have := Finset.mem_range.mp hi; omega
      rw [falling_factorization_eq_unique_shift hkn hil (by omega) hpi]
      have hshift := centralBinom_factorization_shift_eq hp hpi (by omega : 2 * i < p)
      rw [show n - i + i = n by omega] at hshift
      rw [hshift]
      exact (Nat.factorization_prime_le_iff_dvd (by omega : n - i ≠ 0)
        (Nat.centralBinom_ne_zero _)).mpr (h i hil) p hp
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
      exact Nat.zero_le _

#print axioms falling_dvd_centralBinom_iff_consecutive_self

/-- Plentiful trailing digits in the common endpoint make the finitely many
small-prime inequalities automatic, both at the endpoint and its shifts. -/
theorem falling_divisibility_iff_on_progression {n k : ℕ} (hkn : k < n)
    (hprogress : ∀ p : ℕ, p.Prime → p ≤ 2 * k →
      p ^ ((k + 1) * (4 * k + 8)) ∣ n + 1) :
    n.descFactorial (k + 1) ∣ n.centralBinom ↔ ∀ i ≤ k, n - i ∣ (n - i).centralBinom := by
  let C := 4 * k + 8
  let L := (k + 1) * C
  have hbounds (p : ℕ) (hp : p.Prime) (hsp : p ≤ 2 * k) :
      (n.descFactorial (k + 1)).factorization p ≤ n.centralBinom.factorization p ∧
      (∀ i ≤ k, (n - i).factorization p ≤ (n - i).centralBinom.factorization p) := by
    have hpL : p ^ L ∣ n + 1 := hprogress p hp hsp
    have hCL : C ≤ L := by
      dsimp [L]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have hpC : p ^ C ∣ n + 1 := (pow_dvd_pow p hCL).trans hpL
    have hpow : C < p ^ C :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
    have small {x U : ℕ} (hx : x ≠ 0) (hU : p ^ C ∣ U)
        (hdif : U - x ≤ C) (hpos : 0 < U - x) : x.factorization p < C := by
      by_contra! h
      have hd := (hp.pow_dvd_iff_le_factorization hx).mpr h
      have hg := Nat.le_of_dvd hpos (Nat.dvd_sub hU hd)
      omega
    have hshift (i : ℕ) (hi : i ≤ k) : (n - i).factorization p < C := by
      apply small (U := n + 1) (by omega) hpC <;> (try dsimp [C]) <;> omega
    have hcb : L ≤ n.centralBinom.factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp
        (hpL.trans (Nat.succ_dvd_centralBinom n))
    constructor
    · have hne : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := by
        intro i hi
        have := Finset.mem_range.mp hi
        omega
      rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod hne, Finsupp.finsetSum_apply]
      refine le_trans ?_ hcb
      calc
        _ ≤ ∑ _i ∈ Finset.range (k + 1), C := Finset.sum_le_sum fun i hi =>
          (hshift i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).le
        _ = L := by simp [L]
    · have grows (i : ℕ) (hi : i ≤ k) :
          L ≤ (n - i).centralBinom.factorization p + i * C := by
        induction i with
        | zero => simpa using hcb
        | succ j ih =>
          have hj := ih (by omega)
          let m := n - (j + 1)
          have hm : m + 1 = n - j := by dsimp [m]; omega
          have hnum : (2 * (2 * m + 1)).factorization p < C := by
            apply small (U := 4 * (n + 1)) (by positivity) (hpC.mul_left 4)
            · dsimp [m, C]; omega
            · dsimp [m]; omega
          have he := congrArg (fun a : ℕ => a.factorization p) (Nat.succ_mul_centralBinom_succ m)
          simp only [Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.centralBinom_ne_zero _),
            Nat.factorization_mul (show 2 * (2 * m + 1) ≠ 0 by positivity) (Nat.centralBinom_ne_zero _),
            Finsupp.coe_add, Pi.add_apply] at he
          rw [hm] at he
          change L ≤ m.centralBinom.factorization p + (j + 1) * C
          rw [Nat.add_mul, one_mul]
          omega
      intro i hi
      have h := grows i hi
      have hprod : i * C ≤ k * C := Nat.mul_le_mul_right _ hi
      have hL : L = k * C + C := by dsimp [L]; rw [Nat.add_mul, one_mul]
      have hv := hshift i hi
      omega
  exact falling_dvd_centralBinom_iff_consecutive_self hkn
    (fun p hp hsp => (hbounds p hp hsp).1)
    (fun i hi p hp hsp => (hbounds p hp hsp).2 i hi)

#print axioms falling_divisibility_iff_on_progression
