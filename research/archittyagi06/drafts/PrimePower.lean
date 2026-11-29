import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod
  two_dvd_of_isUnitaryPerfect three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq cop2 dvd_two_mul_of_src)

theorem seed_prime_power (d j : ℕ) (hd : d.Prime) (hd2 : d ≠ 2) (hd3 : d % 3 = 2) :
    ∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ≠ 2 ∧
      r ∣ 2 ^ (d ^ (j + 1)) + 1 ∧ ¬ r ∣ 2 ^ (d ^ j) + 1 ∧
      orderOf (4 : ZMod r) = d ^ (j + 1) := by
  have hdo := hd.eq_two_or_odd'.resolve_left hd2
  let m := d ^ j
  have hmo : m % 2 = 1 := Nat.odd_iff.mp (hdo.pow)
  obtain ⟨Q, hQ, hmod⟩ := exists_quot_mod (z := 2 ^ m) hdo
  have h3 := three_dvd_two_pow_add_one hmo
  have hQ3 : Q % 3 = 2 := (Nat.ModEq.of_dvd h3 hmod).trans hd3
  obtain ⟨r, hr, hrQ, hr3⟩ := exists_prime_mod3 Q hQ3
  have hs : r ∣ 2 ^ (d ^ (j + 1)) + 1 := by
    change r ∣ 2 ^ (m * d) + 1
    rw [pow_mul, add_comm, hQ]
    exact dvd_mul_of_dvd_right hrQ _
  have hr2 : r ≠ 2 := by
    rintro rfl
    have ht : 2 ∣ 2 ^ (d ^ (j + 1)) := dvd_pow_self 2 (pow_ne_zero _ hd.ne_zero)
    have := (Nat.dvd_add_right ht).mp hs
    omega
  have hrd : r ≠ d := by
    intro heq
    subst r
    haveI : Fact d.Prime := ⟨hd⟩
    have hv : (2 : ZMod d) ^ (d ^ (j + 1)) = 2 := by
      generalize j + 1 = k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hs
    push_cast at hz
    rw [hv] at hz
    have hzero : ((3 : ℕ) : ZMod d) = 0 := by
      push_cast
      linear_combination hz
    have := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff 3 d).mp hzero)
    have := hd.two_le
    omega
  have hp : ¬ r ∣ 2 ^ m + 1 := by
    intro hv
    have hh := Nat.ModEq.of_dvd hv hmod
    have hr0 := Nat.mod_eq_zero_of_dvd hrQ
    have hrdvd : r ∣ d := Nat.dvd_of_mod_eq_zero (hh.symm.trans hr0)
    exact hrd ((Nat.prime_dvd_prime_iff_eq hr hd).mp hrdvd)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hs
  push_cast at hz
  have hn : (2 : ZMod r) ^ (m * d) = -1 := by
    rw [show m * d = d ^ (j + 1) by rfl]
    exact eq_neg_of_add_eq_zero_left hz
  have h4 (k : ℕ) : (4 : ZMod r) ^ k = ((2 : ZMod r) ^ k) ^ 2 := by
    rw [show (4 : ZMod r) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
  haveI : Fact d.Prime := ⟨hd⟩
  refine ⟨r, hr, hr3, hr2, hs, hp, orderOf_eq_prime_pow ?_ ?_⟩
  · change (4 : ZMod r) ^ m ≠ 1
    intro h
    rw [h4] at h
    obtain ⟨k, hk⟩ := hdo
    have he : (2 : ZMod r) ^ (m * d) = (2 : ZMod r) ^ m := by
      rw [pow_mul, hk, pow_add, pow_one, pow_mul, h, one_pow, one_mul]
    apply hp
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [← he, hn, neg_add_cancel]
  · change (4 : ZMod r) ^ (m * d) = 1
    rw [h4, hn]
    norm_num

theorem repeated_prime_at_order {n d j : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : padicValNat 2 n % 2 = 1)
    (hd : d.Prime) (hd3 : d % 3 = 2) (hdiv : d ^ (j + 1) ∣ padicValNat 2 n) :
    ∃ r ∈ S, r % 3 = 2 ∧ orderOf (4 : ZMod r) = d ^ (j + 1) := by
  have hn := h.2.ne'
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have hd2 : d ≠ 2 := by
    rintro rfl
    have := (dvd_pow_self 2 (by omega : j + 1 ≠ 0)).trans hdiv
    omega
  obtain ⟨r, hr, hr3, hr2, hrD, _, horder⟩ := seed_prime_power d j hd hd2 hd3
  obtain ⟨k, hk⟩ := hdiv
  have hkodd : Odd k :=
    (Nat.odd_mul.mp (hk ▸ Nat.odd_iff.mpr ha)).2
  obtain ⟨Q, hQ, _⟩ := exists_quot_mod (z := 2 ^ (d ^ (j + 1))) hkodd
  have hrd : r ∣ 1 + 2 ^ n.factorization 2 := by
    rw [fact2_eq, hk, pow_mul, hQ]
    exact dvd_mul_of_dvd_left hrD _
  have hrn := (cop2 hr hr2).dvd_of_dvd_mul_left (dvd_two_mul_of_src h h2 hrd)
  have hrpf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn⟩
  have hf : 1 ≤ n.factorization r :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hrpf
  have hb := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.branch_odd h hS h3 ha).2.1
  have hnot : n.factorization r ≠ 1 := fun he => hb r hrpf hr2 he hr3
  exact ⟨r, (hS r).mpr ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩,
    hr3, horder⟩

theorem prime_power_card_le_repeated {n : ℕ} {S T : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : padicValNat 2 n % 2 = 1)
    (hT : ∀ m ∈ T, ∃ d j : ℕ, d.Prime ∧ d % 3 = 2 ∧
      m = d ^ (j + 1) ∧ m ∣ padicValNat 2 n) :
    T.card ≤ (S.filter fun r => r % 3 = 2).card := by
  classical
  let W := S.filter fun r => r % 3 = 2
  let f (r : ℕ) := orderOf (4 : ZMod r)
  have hsub : T ⊆ W.image f := by
    intro m hm
    obtain ⟨d, j, hd, hd3, rfl, hdvd⟩ := hT m hm
    obtain ⟨r, hr, hr3, ho⟩ := repeated_prime_at_order h hS h3 ha hd hd3 hdvd
    exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hr3⟩, ho⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

#print axioms prime_power_card_le_repeated

theorem residue_two_part_dvd_lcm {n b : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : padicValNat 2 n % 2 = 1)
    (hb : b ∣ padicValNat 2 n) (hb3 : ∀ d, d.Prime → d ∣ b → d % 3 = 2) :
    b ∣ (S.filter fun r => r % 3 = 2).lcm (fun r => orderOf (4 : ZMod r)) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro d k hd hk
  cases k with
  | zero => simp
  | succ j =>
    have hd3 := hb3 d hd ((dvd_pow_self d (by omega : j + 1 ≠ 0)).trans hk)
    obtain ⟨r, hr, hr3, ho⟩ := repeated_prime_at_order h hS h3 ha hd hd3 (hk.trans hb)
    exact ho ▸ Finset.dvd_lcm (Finset.mem_filter.mpr ⟨hr, hr3⟩)

#print axioms residue_two_part_dvd_lcm
