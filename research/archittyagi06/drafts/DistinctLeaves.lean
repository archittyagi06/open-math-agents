import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2

-- Refines the leaf estimate in ChristFollower873461's reduction (#41764).
-- The three exceptional leaf weights can each occur at most once.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen prime_dvd_prime_pow one_add_le_B B_anti mersenne_bound
   two_pow_of_no_odd_prime one_le_fact3 two_le_fact3 kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

set_option maxHeartbeats 2000000 in
private theorem impossible_without_five_seven {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P) (hm : 10 ≤ m)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (h5 : 5 ∉ P) (h7 : 7 ∉ P) : False := by
  classical
  let B := fun p : ℕ => if p = 3 ∨ p = 7 then (1 : ℚ) else ((p : ℚ) + 1) / (p - 1)
  have hB {p : ℕ} (hp : p ∈ P) : B p = ((p : ℚ) + 1) / (p - 1) := by
    have hne : ¬ (p = 3 ∨ p = 7) := by rintro (rfl | rfl); exact h3 hp; exact h7 hp
    simp [B, hne]
  have hBpos {p : ℕ} (hp : p ∈ P) : 0 < B p := by
    rw [hB hp]
    have htwo : (2 : ℚ) ≤ p := by exact_mod_cast (hP p hp).1.two_le
    exact div_pos (by positivity) (by linarith)
  obtain ⟨L, hL, hleaf, htop⟩ := master_gen hP (prime_dvd_prime_pow Nat.prime_three)
    (by decide) E B (fun p hp => by rw [hB hp]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩)
    (fun p hp c hc _ _ hne => False.elim (hne (hB hc)))
  let T := L.filter (fun q => 3 ∣ q + 1)
  let M := L.filter (fun q => ¬ 3 ∣ q + 1)
  have hT : T ⊆ P := (Finset.filter_subset _ _).trans hL
  have hM : M ⊆ P := (Finset.filter_subset _ _).trans hL
  have hbudget : ∑ q ∈ T, (q + 1).factorization 3 ≤ 7 := by
    have hconn := budget_kernel3 hP h3 E hT
    have hne : ∏ q ∈ T, (q + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
    rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (mul_ne_zero (by positivity) hne),
      Nat.factorization_mul (by positivity) hne, Finsupp.add_apply,
      Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply] at hconn
    by_contra! hlarge
    apply hconn
    change 7 + 1 ≤ (2 ^ m + 1).factorization 3 + ∑ q ∈ T, (q + 1).factorization 3
    omega
  let C := fun q : ℕ => if q = 11 then (96 / 85 : ℚ) else
    if q = 23 then 192 / 187 else if q = 29 then 120 / 119 else 1
  have hC (q : ℕ) : 1 ≤ C q := by
    unfold C
    split <;> try split <;> try split <;> norm_num
  have hC0 (q : ℕ) : 0 ≤ C q := le_trans (by norm_num) (hC q)
  let K : Finset ℕ := {11, 23, 29}
  have hCprod : ∏ q ∈ T, C q ≤ 96 / 85 * (192 / 187) * (120 / 119) := by
    have hcancel : ∏ q ∈ T ∩ K, C q = ∏ q ∈ T, C q := by
      apply Finset.prod_subset Finset.inter_subset_left
      intro q hq hqK
      have hnot : q ∉ K := fun h => hqK (Finset.mem_inter.mpr ⟨hq, h⟩)
      have hnot' : q ≠ 11 ∧ q ≠ 23 ∧ q ≠ 29 := by simpa [K] using hnot
      simp [C, hnot'.1, hnot'.2.1, hnot'.2.2]
    rw [← hcancel]
    calc
      _ ≤ ∏ q ∈ K, C q :=
        Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
          (fun q _ => hC0 q) (fun q _ _ => hC q)
      _ = _ := by norm_num [K, C, Finset.prod_insert]
  have hterm (q : ℕ) (hq : q ∈ T) :
      B q ≤ C q * (17 / 16 : ℚ) ^ (q + 1).factorization 3 := by
    have hp := hT hq
    have hdiv : 3 ∣ q + 1 := (Finset.mem_filter.mp hq).2
    have h1 := one_le_fact3 (x := q + 1) (by omega) hdiv
    have hpow : (17 / 16 : ℚ) ^ 1 ≤ (17 / 16 : ℚ) ^ (q + 1).factorization 3 :=
      pow_le_pow_right₀ (by norm_num) h1
    rw [hB hp]
    by_cases h11 : q = 11
    · subst q
      exact (by norm_num [C] : ((11 : ℚ) + 1) / (11 - 1) ≤ C 11 * (17 / 16 : ℚ) ^ 1).trans
        (mul_le_mul_of_nonneg_left hpow (hC0 11))
    by_cases h23 : q = 23
    · subst q
      exact (by norm_num [C] : ((23 : ℚ) + 1) / (23 - 1) ≤ C 23 * (17 / 16 : ℚ) ^ 1).trans
        (mul_le_mul_of_nonneg_left hpow (hC0 23))
    by_cases h29 : q = 29
    · subst q
      exact (by norm_num [C] : ((29 : ℚ) + 1) / (29 - 1) ≤ C 29 * (17 / 16 : ℚ) ^ 1).trans
        (mul_le_mul_of_nonneg_left hpow (hC0 29))
    by_cases h17 : q = 17
    · subst q
      have h2 := two_le_fact3 (x := 18) (by decide) (by decide)
      exact (by norm_num [C] : ((17 : ℚ) + 1) / (17 - 1) ≤ C 17 * (17 / 16 : ℚ) ^ 2).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h2) (hC0 17))
    have h41 : 41 ≤ q := by
      by_contra! hsmall
      have hprime := (hP q hp).1
      have h2 := (hP q hp).2
      have h5ne : q ≠ 5 := fun e => h5 (e ▸ hp)
      clear * - hsmall hprime h2 h5ne h11 h23 h29 h17 hdiv
      interval_cases q <;> norm_num at *
    exact (B_anti (by decide) h41).trans
      ((by norm_num : ((41 : ℚ) + 1) / (41 - 1) ≤ (17 / 16 : ℚ) ^ 1).trans
        (by simpa [C, h11, h23, h29] using hpow))
  have hweight : ∏ q ∈ T, B q ≤
      (96 / 85 * (192 / 187) * (120 / 119)) * (17 / 16 : ℚ) ^ 7 := by
    calc
      _ ≤ ∏ q ∈ T, (C q * (17 / 16 : ℚ) ^ (q + 1).factorization 3) :=
        Finset.prod_le_prod (fun q hq => (hBpos (hT hq)).le) hterm
      _ = (∏ q ∈ T, C q) * (17 / 16 : ℚ) ^ (∑ q ∈ T, (q + 1).factorization 3) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := mul_le_mul hCprod (pow_le_pow_right₀ (by norm_num) hbudget)
        (by positivity) (by norm_num)
  have hmer := mersenne_bound B M (fun q hq => (hP q (hM hq)).1)
    (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hd => by
      have hc3 := Finset.mem_singleton.mp (hleaf q (Finset.mem_filter.mp hq).1 c hc hc2 hd)
      subst c
      exact (Finset.mem_filter.mp hq).2 hd))
    (fun q hq => ⟨hBpos (hM hq), (hB (hM hq)).le⟩) (by norm_num [B])
  norm_num [B] at hmer
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) B
  change (∏ q ∈ T, B q) * (∏ q ∈ M, B q) = _ at hsplit
  rw [← hsplit] at htop
  have h2m : (1024 : ℚ) ≤ 2 ^ m := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hm
  have hbase : 1 + 1 / (2 : ℚ) ^ m ≤ 1 + 1 / 1024 := by gcongr
  have htm := mul_le_mul hweight hmer
    (Finset.prod_nonneg (fun q hq => (hBpos (hM hq)).le)) (by norm_num)
  have ha := mul_le_mul
    (mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ ((1 + 3 ^ 7 : ℕ) : ℚ) / (3 ^ 7 : ℕ)))
    htm (mul_nonneg (Finset.prod_nonneg (fun q hq => (hBpos (hT hq)).le))
      (Finset.prod_nonneg (fun q hq => (hBpos (hM hq)).le))) (by positivity)
  have habs := htop.trans ha
  norm_num at habs

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2.H1 := by
  refine ⟨0, ?_⟩
  intro n h iff3 he hm _ _ _ _ h5 h7 _
  exfalso
  have hn0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hh =>
      hr3 ((iff3 r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hp, E⟩ := kernel_balance_one h h3pf (by decide) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  exact impossible_without_five_seven hp (by simp) (by omega) E
    (fun hp => h5 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)))
    (fun hp => h7 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)))
