import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod
  two_dvd_of_isUnitaryPerfect three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq cop2 dvd_two_mul_of_src)

theorem seed_prime_mod_eight (d : ℕ) (hd : d.Prime) (hd2 : d ≠ 2) (hd3 : d ≠ 3) :
    ∃ r : ℕ, r.Prime ∧ r % 8 = 3 ∧ r ≠ 3 ∧ r ∣ 2 ^ d + 1 ∧
      orderOf (4 : ZMod r) = d := by
  have hdo := hd.eq_two_or_odd'.resolve_left hd2
  obtain ⟨Q, hQ, hQd⟩ := exists_quot_mod (z := 2) hdo
  norm_num at hQ
  have hdle : 3 ≤ d := by have := hd.two_le; omega
  have h8 : 8 ∣ 2 ^ d := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide]
    exact pow_dvd_pow 2 hdle
  have hQ8 : Q % 8 = 3 := by omega
  have hQ0 : Q ≠ 0 := by omega
  have hQ3 : ¬ 3 ∣ Q := by
    have hnd : ¬ 3 ∣ d := by
      intro h
      exact hd3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hd).mp h).symm)
    intro h
    apply hnd
    exact Nat.dvd_of_mod_eq_zero (hQd.symm.trans (Nat.mod_eq_zero_of_dvd h))
  have seed_dvd (r : ℕ) (hr : r ∣ Q) : r ∣ 2 ^ d + 1 := by
    rw [add_comm, hQ]
    exact dvd_mul_of_dvd_right hr 3
  have seed_neg (r : ℕ) (hr : r ∣ Q) : (2 : ZMod r) ^ d = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (seed_dvd r hr)
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have residues (r : ℕ) (hr : r.Prime) (hrQ : r ∣ Q) : r % 8 = 1 ∨ r % 8 = 3 := by
    haveI : Fact r.Prime := ⟨hr⟩
    have hr2 : r ≠ 2 := by rintro rfl; omega
    apply (ZMod.exists_sq_eq_neg_two_iff hr2).mp
    refine ⟨(2 : ZMod r) ^ ((d + 1) / 2), ?_⟩
    rw [← pow_two, ← pow_mul, show (d + 1) / 2 * 2 = d + 1 by
      have := Nat.odd_iff.mp hdo
      omega, pow_succ, seed_neg r hrQ]
    ring
  obtain ⟨r, hrmem, hr8⟩ : ∃ r ∈ Q.primeFactors, r % 8 = 3 := by
    by_contra! hn
    have H (p : ℕ) (hp : p ∈ Q.primeFactors) : p ^ Q.factorization p % 8 = 1 := by
      rcases residues p (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp) with h | h
      · rw [Nat.pow_mod, h, one_pow]
        decide
      · exact (hn p hp h).elim
    have e := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_primeFactors_pow_self hQ0
    have he : Q % 8 = 1 := by
      rw [← e, Finset.prod_nat_mod, Finset.prod_congr rfl H, Finset.prod_const_one]
      decide
    omega
  have hr := Nat.prime_of_mem_primeFactors hrmem
  have hrQ := Nat.dvd_of_mem_primeFactors hrmem
  have hr3 : r ≠ 3 := by rintro rfl; exact hQ3 hrQ
  haveI : Fact d.Prime := ⟨hd⟩
  refine ⟨r, hr, hr8, hr3, seed_dvd r hrQ, orderOf_eq_prime ?_ ?_⟩
  · rw [show (4 : ZMod r) = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul, seed_neg r hrQ]
    norm_num
  · intro h
    have hz : ((3 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination h
    exact hr3 (((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hz)))

#print axioms seed_prime_mod_eight

theorem repeated_prime_at_prime_order_of_no_residue_two {n d : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : padicValNat 2 n % 2 = 1)
    (hd : d.Prime) (hdvd : d ∣ padicValNat 2 n) (hS3 : ∀ r ∈ S, r % 3 ≠ 2) :
    ∃ r ∈ S, r % 8 = 3 ∧ orderOf (4 : ZMod r) = d := by
  have hn := h.2.ne'
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have hd2 : d ≠ 2 := by rintro rfl; omega
  have hb := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.branch_odd h hS h3 ha
  have hd3 : d ≠ 3 := by
    rintro rfl
    exact hb.1 (Nat.mod_eq_zero_of_dvd hdvd)
  obtain ⟨r, hr, hr8, hr3, hseed, horder⟩ := seed_prime_mod_eight d hd hd2 hd3
  have hr2 : r ≠ 2 := by omega
  obtain ⟨k, hk⟩ := hdvd
  have hkodd : Odd k := (Nat.odd_mul.mp (hk ▸ Nat.odd_iff.mpr ha)).2
  obtain ⟨Q, hQ, _⟩ := exists_quot_mod (z := 2 ^ d) hkodd
  have hrd : r ∣ 1 + 2 ^ n.factorization 2 := by
    rw [fact2_eq, hk, pow_mul, hQ]
    exact dvd_mul_of_dvd_left hseed _
  have hrn := (cop2 hr hr2).dvd_of_dvd_mul_left (dvd_two_mul_of_src h h2 hrd)
  have hrpf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn⟩
  have hpos := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hrpf
  have hrf : 2 ≤ n.factorization r := by
    by_contra! he
    have he1 : n.factorization r = 1 := by omega
    have hmod3 := hb.2.1 r hrpf hr2 he1
    have hrmod : r % 3 = 1 := by
      have hr0 : r % 3 ≠ 0 := by
        intro h0
        exact hr3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp
          (Nat.dvd_of_mod_eq_zero h0)).symm)
      omega
    let B := (r + 1) / 4
    have hB : r + 1 = 4 * B := by dsimp [B]; omega
    have hB3 : B % 3 = 2 := by omega
    have hB2 : B % 2 = 1 := by omega
    obtain ⟨s, hs, hsB, hs3⟩ := exists_prime_mod3 B hB3
    have hs2 : s ≠ 2 := by rintro rfl; omega
    have hsD : s ∣ 1 + r ^ n.factorization r := by
      rw [he1, pow_one, add_comm, hB]
      exact dvd_mul_of_dvd_right hsB _
    have hsn := (cop2 hs hs2).dvd_of_dvd_mul_left (dvd_two_mul_of_src h hrpf hsD)
    have hspf := Nat.mem_primeFactors.mpr ⟨hs, hsn, hn⟩
    have hspos := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hspf
    have hsne : n.factorization s ≠ 1 := fun h1 => hb.2.1 s hspf hs2 h1 hs3
    exact hS3 s ((hS s).mpr ⟨hs, hs2, (hs.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩) hs3
  exact ⟨r, (hS r).mpr ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization hn).mpr hrf⟩, hr8, horder⟩

#print axioms repeated_prime_at_prime_order_of_no_residue_two

theorem distinct_exponent_primes_le_repeated_of_no_residue_two {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : padicValNat 2 n % 2 = 1)
    (hS3 : ∀ r ∈ S, r % 3 ≠ 2) :
    (padicValNat 2 n).primeFactors.card ≤ (S.filter fun r => r % 8 = 3).card := by
  classical
  let W := S.filter fun r => r % 8 = 3
  let f (r : ℕ) := orderOf (4 : ZMod r)
  have hsub : (padicValNat 2 n).primeFactors ⊆ W.image f := by
    intro d hd
    obtain ⟨r, hr, hr8, hord⟩ :=
      repeated_prime_at_prime_order_of_no_residue_two h hS h3 ha
        (Nat.prime_of_mem_primeFactors hd) (Nat.dvd_of_mem_primeFactors hd) hS3
    exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hr8⟩, hord⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

#print axioms distinct_exponent_primes_le_repeated_of_no_residue_two
