import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-! Restrictions on prime factors of the binary seed in the repeated-five case. -/

namespace EvenFiveSeed

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_prime_mod3 five_dvd_two_pow_add_one one_add_pow_dvd_of_odd_mul facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem seed_residue (a m t : ℕ) (h : 2 ^ t % m = 1 % m) :
    (2 ^ a + 1) % m = (2 ^ (a % t) + 1) % m := by
  have he : (2 ^ (t * (a / t))) ≡ 1 [MOD m] := by
    rw [pow_mul]
    simpa using (show 2 ^ t ≡ 1 [MOD m] from h).pow (a / t)
  have hm : 2 ^ a ≡ 2 ^ (a % t) [MOD m] := calc
    2 ^ a = 2 ^ (a % t) * 2 ^ (t * (a / t)) := by
      rw [← pow_add, Nat.mod_add_div]
    _ ≡ 2 ^ (a % t) * 1 [MOD m] := (Nat.ModEq.refl _).mul he
    _ = _ := by simp
  exact hm.add (Nat.ModEq.refl 1)

theorem fortyOne_dvd_of_twentyFive_dvd {a : ℕ} (h : 25 ∣ 2 ^ a + 1) :
    41 ∣ 2 ^ a + 1 := by
  have ha := Nat.mod_eq_zero_of_dvd h
  rw [seed_residue a 25 20 (by decide)] at ha
  have checked : ∀ j : Fin 20, (2 ^ j.val + 1) % 25 = 0 → j.val = 10 := by
    decide +kernel
  have hm := checked ⟨a % 20, Nat.mod_lt _ (by decide)⟩ ha
  have lift := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10) (e := a) hm
  have hsmall : 41 ∣ (1 + 2 ^ 10 : ℕ) := by decide
  simpa only [Nat.add_comm] using hsmall.trans lift

/-- If 13 already supplies the simple prime 7, the binary seed has exactly one factor of 5. -/
theorem binary_seed_single_five {a : ℕ} (ha : a % 4 = 2)
    (h41 : ¬ 41 ∣ 2 ^ a + 1) : 5 ∣ 2 ^ a + 1 ∧ ¬ 25 ∣ 2 ^ a + 1 :=
  ⟨five_dvd_two_pow_add_one ha, fun h => h41 (fortyOne_dvd_of_twentyFive_dvd h)⟩

/-- Removing the unique factor 5 leaves no prime congruent to 2 modulo 3,
provided each such prime would consume a separate copy of the simple prime 3. -/
theorem seed_other_prime_mod_three {a : ℕ} (ha : a % 4 = 2)
    (h41 : ¬ 41 ∣ 2 ^ a + 1)
    (hsquare : ∀ q : ℕ, q.Prime → q ≠ 5 → ¬ q*q ∣ 2 ^ a + 1)
    (hunique : ∀ q r : ℕ, q.Prime → r.Prime → q ≠ 5 → r ≠ 5 →
      q ∣ 2 ^ a + 1 → r ∣ 2 ^ a + 1 → q % 3 = 2 → r % 3 = 2 → q = r)
    {q : ℕ} (hq : q.Prime) (hn5 : q ≠ 5) (hqd : q ∣ 2 ^ a + 1) : q % 3 = 1 := by
  have hseed : (2 ^ a + 1) % 3 = 2 := by
    rw [seed_residue a 3 2 (by decide), show a % 2 = 0 by omega]
    decide
  obtain ⟨s, hs⟩ := (binary_seed_single_five ha h41).1
  have hs5 : ¬ 5 ∣ s := by
    rintro ⟨w, hw⟩
    exact (binary_seed_single_five ha h41).2 ⟨w, by rw [hs, hw]; ring⟩
  have hs3 : s % 3 = 1 := by
    rw [hs, Nat.mul_mod] at hseed
    omega
  have hqd' : q ∣ s := by
    rw [hs] at hqd
    exact (hq.dvd_mul.mp hqd).resolve_left
      (fun h => hn5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp h))
  obtain ⟨t, ht⟩ := hqd'
  have hmod : (q % 3 * (t % 3)) % 3 = 1 := by rw [← Nat.mul_mod, ← ht, hs3]
  by_cases hq3 : q % 3 = 2
  · have ht3 : t % 3 = 2 := by
      rw [hq3] at hmod
      omega
    obtain ⟨r, hr, hrt, hr3⟩ := exists_prime_mod3 t ht3
    have hrs : r ∣ s := hrt.trans (ht ▸ dvd_mul_left t q)
    have hr5 : r ≠ 5 := fun h => hs5 (h ▸ hrs)
    have hrs' : r ∣ 2 ^ a + 1 := hrs.trans (hs ▸ dvd_mul_left s 5)
    have he := hunique q r hq hr hn5 hr5 hqd hrs' hq3 hr3
    subst r
    obtain ⟨v,hv⟩ := hrt
    exact False.elim (hsquare q hq hn5 ⟨5 * v, by rw [hs, ht, hv]; ring⟩)
  · by_contra! h
    have hz : q % 3 = 0 := by omega
    simp [hz] at hmod

/-- Every nonfive prime factor of the binary seed is 1 modulo 3 in the
repeated-five branch with both exponents 2 modulo 4. -/
theorem seed_prime_residue {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ha : padicValNat 2 n % 4 = 2) (he : n.factorization 5 % 4 = 2)
    (hq : q.Prime) (hq5 : q ≠ 5) (hqd : q ∣ 2 ^ (padicValNat 2 n) + 1) :
    q % 3 = 1 := by
  obtain ⟨hP, _, E⟩ := setup hn hs
  obtain ⟨_, hmem, huniq, _, hsq, _, hcore, _⟩ := facts hP (hK5 (n.factorization 5)) E
  have hcore13 : 13 ∣ 1 + 5 ^ n.factorization 5 :=
    (by decide : 13 ∣ 1 + 5 ^ 2).trans (one_add_pow_dvd_of_odd_mul (z := 5) he)
  have h41 : ¬ 41 ∣ 2 ^ (padicValNat 2 n) + 1 := by
    intro h
    have in41 := hmem 41 (by decide) (by decide) (by decide) h
    have in13 := hcore 13 (by decide) (by decide) (by decide) hcore13
    have conflict := huniq 7 (by decide) (by decide) (by decide)
      41 in41 13 in13 (by decide) (by decide)
    omega
  have odd_seed : ¬ 2 ∣ 2 ^ (padicValNat 2 n) + 1 := by
    have hd : 2 ∣ 2 ^ (padicValNat 2 n) := dvd_pow_self 2 (by omega)
    intro h
    have := Nat.dvd_sub h hd
    simp at this
  refine seed_other_prime_mod_three ha h41 (fun r hr hr5 h => ?_) ?_ hq hq5 hqd
  · have h2 : r ≠ 2 := by
      rintro rfl
      exact odd_seed ((dvd_mul_right 2 2).trans h)
    exact hsq r hr h2 (by simpa using hr5) h
  · intro p r hp hr hp5 hr5 hpd hrd hp3 hr3
    have hp2 : p ≠ 2 := fun h => odd_seed (h ▸ hpd)
    have hr2 : r ≠ 2 := fun h => odd_seed (h ▸ hrd)
    have inP := hmem p hp hp2 (by simpa using hp5) hpd
    have inR := hmem r hr hr2 (by simpa using hr5) hrd
    exact huniq 3 (by decide) (by decide) (by decide) p inP r inR
      (Nat.dvd_of_mod_eq_zero (by omega)) (Nat.dvd_of_mod_eq_zero (by omega))

#print axioms fortyOne_dvd_of_twentyFive_dvd
#print axioms seed_other_prime_mod_three
#print axioms seed_prime_residue

end EvenFiveSeed
