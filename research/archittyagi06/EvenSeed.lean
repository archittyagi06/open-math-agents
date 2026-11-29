import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

theorem two_pow_succ_dvd_sub_one_of_seed {b e q s : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hs : 2 ^ s ∣ e) (hd : q ∣ b ^ e + 1) :
    2 ^ (s + 1) ∣ q - 1 := by
  obtain ⟨k, rfl⟩ := hs
  rw [mul_comm (2 ^ s) k, pow_mul] at hd
  obtain ⟨j, hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hq2 hd
  exact ⟨j, by rw [hj, Nat.add_sub_cancel, mul_comm]⟩

theorem two_pow_add_two_dvd_sub_one_of_even_seed {e q s : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hs2 : 2 ≤ s) (hs : 2 ^ s ∣ e)
    (hd : q ∣ 2 ^ e + 1) :
    2 ^ (s + 2) ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have h8 : 8 ∣ q - 1 :=
    (show 8 ∣ 2 ^ (s + 1) by
      rw [show (8 : ℕ) = 2 ^ 3 by decide]
      exact pow_dvd_pow 2 (by omega)).trans
        (two_pow_succ_dvd_sub_one_of_seed hq hq2 hs hd)
  have hq8 : q % 8 = 1 := by have := hq.two_le; omega
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl hq8)
  have hx2 : x ^ 2 = (2 : ZMod q) := by rw [pow_two, ← hx]
  have hzero : (2 : ZMod q) ^ e + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hz : (((x.val ^ (2 * e) + 1 : ℕ) : ZMod q)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, pow_mul, hx2, hzero]
  have hde : q ∣ x.val ^ (2 * e) + 1 :=
    (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hs' : 2 ^ (s + 1) ∣ 2 * e := by
    rw [pow_succ, mul_comm (2 ^ s) 2]
    exact mul_dvd_mul_left 2 hs
  exact two_pow_succ_dvd_sub_one_of_seed hq hq2 hs' hde

#print axioms two_pow_add_two_dvd_sub_one_of_even_seed

theorem source_chain_quadratic_bound {M z : ℕ} (hz : 0 < z)
    (hMz : M ∣ z - 1) (q k : ℕ → ℕ) (hq0 : q 0 = z)
    (hstep : ∀ i, q (i + 1) + 1 = k i * q i)
    (hk : ∀ i, 2 ≤ k i)
    {l : ℕ} (hchanged : ∃ j < l, 4 ≤ k j) (hend : M ∣ q l - 1) :
    (M + 1) * z ≤ q l := by
  have inv (i : ℕ) : ∃ b : ℕ, 1 ≤ b ∧ ((∃ j < i, 4 ≤ k j) → 3 ≤ b) ∧
      q i ≡ b [MOD M] ∧ b * z ≤ q i := by
    induction i with
    | zero =>
      refine ⟨1, le_rfl, by rintro ⟨j, hj, _⟩; omega, ?_, by simp [hq0]⟩
      rw [hq0]
      exact (Nat.modEq_of_dvd' (by omega : 1 ≤ z) hMz).symm
    | succ i ih =>
      obtain ⟨b, hb, hbi, hm, hbound⟩ := ih
      have hkb : 2 ≤ k i * b := by simpa using Nat.mul_le_mul (hk i) hb
      have hadd : (k i * b - 1) + 1 = k i * b := Nat.sub_add_cancel (by omega)
      refine ⟨k i * b - 1, by omega, ?_, ?_, ?_⟩
      · rintro ⟨j, hj, hjk⟩
        have h4 : 4 ≤ k i * b := by
          by_cases he : j = i
          · subst j
            simpa using Nat.mul_le_mul hjk hb
          · exact (by decide : 4 ≤ 2 * 3).trans
              (Nat.mul_le_mul (hk i) (hbi ⟨j, by omega, hjk⟩))
        omega
      · apply Nat.ModEq.add_right_cancel' 1
        rw [hstep, hadd]
        exact hm.mul_left _
      · have hm' := Nat.mul_le_mul_left (k i) hbound
        rw [← hstep i] at hm'
        have hmul : (k i * b - 1) * z + z = k i * (b * z) := by
          calc
            _ = ((k i * b - 1) + 1) * z := by rw [Nat.add_mul, one_mul]
            _ = _ := by rw [hadd, Nat.mul_assoc]
        omega
  obtain ⟨b, _, hb, hm, hbound⟩ := inv l
  have hb3 := hb hchanged
  have hqpos : 1 ≤ q l := by
    have h := Nat.mul_le_mul (show 1 ≤ b by omega) (show 1 ≤ z by omega)
    omega
  have hbdiv : M ∣ b - 1 := ((Nat.modEq_of_dvd' hqpos hend).trans hm).dvd'
  have hble : M + 1 ≤ b := by
    have := Nat.le_of_dvd (show 0 < b - 1 by omega) hbdiv
    omega
  exact (Nat.mul_le_mul_right z hble).trans hbound

#print axioms source_chain_quadratic_bound

/-- An even-multiplier chain reaching the same congruence class either consists
entirely of doubling steps or reaches size at least `(M + 1) * z`. -/
theorem source_chain_doubling_or_quadratic {M z : ℕ} (hz : 0 < z)
    (hMz : M ∣ z - 1) (q k : ℕ → ℕ) (hq0 : q 0 = z)
    (hstep : ∀ i, q (i + 1) + 1 = k i * q i)
    (hk : ∀ i, 2 ≤ k i ∧ Even (k i))
    (l : ℕ) (hend : M ∣ q l - 1) :
    q l = 2 ^ l * (z - 1) + 1 ∨ (M + 1) * z ≤ q l := by
  by_cases h : ∀ i < l, k i = 2
  · left
    have form : ∀ i ≤ l, q i = 2 ^ i * (z - 1) + 1 := by
      intro i hi
      induction i with
      | zero => simpa [hq0] using (Nat.sub_add_cancel (by omega : 1 ≤ z)).symm
      | succ i ih =>
        have he := hstep i
        rw [h i (by omega), ih (by omega)] at he
        rw [pow_succ']
        rw [Nat.mul_assoc]
        omega
    exact form l le_rfl
  · right
    push Not at h
    obtain ⟨i, hi, hne⟩ := h
    have he := Nat.even_iff.mp (hk i).2
    have hmin := (hk i).1
    exact source_chain_quadratic_bound hz hMz q k hq0 hstep
      (fun j => (hk j).1) ⟨i, hi, by omega⟩ hend

#print axioms source_chain_doubling_or_quadratic

/-- A prime factor of a Fermat number congruent to 2 modulo 3 cannot be
fed through a chain of shifted primes by a second Fermat factor unless the
Fermat number is large enough to contain their product. -/
theorem fermat_factor_chain_size {s z l : ℕ} (hs : 2 ≤ s) (hl : 0 < l)
    (hz : z.Prime) (hz3 : z % 3 = 2) (hz2 : z ≠ 2)
    (hzd : z ∣ 2 ^ (2 ^ s) + 1) (q k : ℕ → ℕ) (hq0 : q 0 = z)
    (hstep : ∀ i, q (i + 1) + 1 = k i * q i)
    (hk : ∀ i, 2 ≤ k i ∧ Even (k i))
    (hq1 : (q 1).Prime) (hql : (q l).Prime) (hql2 : q l ≠ 2)
    (hqld : q l ∣ 2 ^ (2 ^ s) + 1) :
    (2 ^ (s + 2) + 1) * z * z ≤ 2 ^ (2 ^ s) + 1 := by
  let M := 2 ^ (s + 2)
  have hk0 : 4 ≤ k 0 := by
    have h := (hk 0).1
    have hm := Nat.even_iff.mp (hk 0).2
    by_contra! hlt
    have he : k 0 = 2 := by omega
    have hq : q 1 + 1 = 2 * z := by simpa [he, hq0] using hstep 0
    have hd : 3 ∣ q 1 := by omega
    have hh := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq1).mp hd
    have hzle := hz.two_le
    omega
  have hzM : M ∣ z - 1 :=
    two_pow_add_two_dvd_sub_one_of_even_seed hz hz2 hs dvd_rfl hzd
  have hqM : M ∣ q l - 1 :=
    two_pow_add_two_dvd_sub_one_of_even_seed hql hql2 hs dvd_rfl hqld
  have hlow := source_chain_quadratic_bound hz.pos hzM q k hq0 hstep
    (fun i => (hk i).1) ⟨0, hl, hk0⟩ hqM
  have hM : 0 < M := by dsimp [M]; positivity
  have hlt : z < q l := by
    have hmul : 2 * z ≤ (M + 1) * z := Nat.mul_le_mul_right _ (by omega)
    have := hz.pos
    omega
  have hcop := (Nat.coprime_primes hz hql).mpr (ne_of_lt hlt)
  have hprod := hcop.mul_dvd_of_dvd_of_dvd hzd hqld
  calc
    _ = z * ((M + 1) * z) := by dsimp [M]; ac_rfl
    _ ≤ z * q l := Nat.mul_le_mul_left _ hlow
    _ ≤ _ := Nat.le_of_dvd (by positivity) hprod

#print axioms fermat_factor_chain_size
