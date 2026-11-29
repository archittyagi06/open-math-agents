import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-! The exhausted three-adic budget constrains every divisor of the odd
exponent of the sole repeated odd prime 5. -/

namespace OddFiveExponent

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3 facts S_sq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem shifted_power_mod_period (x d m t : ℕ) (h : x ^ t ≡ 1 [MOD m]) :
    (1 + x ^ d) % m = (1 + x ^ (d % t)) % m := by
  have hg : x ^ (t * (d / t)) ≡ 1 [MOD m] := by
    rw [pow_mul]
    simpa using h.pow (d/t)
  have hm : x ^ d ≡ x ^ (d % t) [MOD m] := calc
    x ^ d = x ^ (d % t) * x ^ (t * (d / t)) := by rw [← pow_add, Nat.mod_add_div]
    _ ≡ x ^ (d % t) * 1 [MOD m] := (Nat.ModEq.refl _).mul hg
    _ = _ := by simp
  exact (Nat.ModEq.refl 1).add hm

theorem clean_odd_five_seed {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (he : Odd (n.factorization 5)) (hd : d ∣ n.factorization 5) :
    ∃ m : ℕ, 1+5^d = 6*m ∧ ∀ v : ℕ, v ∣ m → v%3=1 := by
  obtain ⟨w, hw⟩ := hd
  have dh : Odd d := (Nat.odd_mul.mp (hw ▸ he)).1
  have wh : Odd w := (Nat.odd_mul.mp (hw ▸ he)).2
  have lift : 1+5^d ∣ 1+5^n.factorization 5 := by
    rw [hw,pow_mul]
    simpa only [one_pow] using wh.nat_add_dvd_pow_add_pow 1 (5^d)
  have six : 6 ∣ 1+5^d := by
    simpa only [one_pow] using dh.nat_add_dvd_pow_add_pow 1 5
  obtain ⟨m, hm⟩ := six
  obtain ⟨hP, _, E⟩ := setup hn hs
  obtain ⟨_, _, _, _, _, _, hmem, hexcl⟩ := facts hP (hK5 (n.factorization 5)) E
  have hd3 : 3 ∣ 1+5^d := (by decide : 3∣6).trans ⟨m,hm⟩
  have hcore3 := hd3.trans lift
  have h3 : ¬ 3 ∣ m := by
    intro h
    have h9 : 9 ∣ 1+5^d := by
      obtain ⟨k,hk⟩ := h
      exact ⟨2*k,by rw [hm,hk]; ring⟩
    exact S_sq hP (hK5 (n.factorization 5)) E (c := 3) (by decide) (by decide) (by decide)
      (((h9.trans lift).mul_left _).mul_right _)
  have hm2 : ¬ 2 ∣ m := by
    intro h
    obtain ⟨k,hk⟩ := h
    have rv := shifted_power_mod_period 5 d 4 1 (by decide)
    rw [Nat.mod_one, pow_zero, hm, hk] at rv
    omega
  have hm5 : ¬ 5 ∣ m := by
    intro h
    have dv : 5 ∣ 1+5^d := h.trans (hm ▸ dvd_mul_left m 6)
    have pd : 5 ∣ 5^d := dvd_pow_self 5 (by
      have := Nat.odd_iff.mp dh
      omega)
    have bad := Nat.dvd_sub dv pd
    have eq : 1+5^d-5^d=1 := by omega
    rw [eq] at bad
    norm_num at bad
  refine ⟨m,hm,fun v hv => ?_⟩
  by_contra! not_one
  have hn0 : v % 3 ≠ 0 := fun hz => h3 ((Nat.dvd_of_mod_eq_zero hz).trans hv)
  have md : v % 3 = 2 := by omega
  obtain ⟨q, hq, hqv, hq3⟩ := exists_prime_mod3 v md
  have hqm := hqv.trans hv
  have hq2 : q ≠ 2 := fun eq => hm2 (eq ▸ hqm)
  have hq5 : q ≠ 5 := fun eq => hm5 (eq ▸ hqm)
  have dq := (hqm.trans (hm ▸ dvd_mul_left m 6)).trans lift
  have inP := hmem q hq hq2 (by simpa using hq5) dq
  exact hexcl 3 (by decide) (by decide) (by decide) hcore3 q inP
    (Nat.dvd_of_mod_eq_zero (by omega))

theorem five_exponent_divisor_one_mod_three {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (he : Odd (n.factorization 5)) (hd : d ∣ n.factorization 5) : d%3=1 := by
  obtain ⟨m,hm,clean⟩ := clean_odd_five_seed hn hs he hd
  have rem := clean m (dvd_refl m)
  obtain ⟨w,hw⟩ := hd
  have dh : Odd d := (Nat.odd_mul.mp (hw ▸ he)).1
  have rr := shifted_power_mod_period 5 d 18 6 (by decide)
  rw [hm] at rr
  have oddmod := Nat.odd_iff.mp dh
  have hd6 : d%6=1 ∨ d%6=3 ∨ d%6=5 := by omega
  rcases hd6 with h | h | h
  · omega
  · rw [h] at rr
    norm_num at rr
    omega
  · rw [h] at rr
    norm_num at rr
    omega

private theorem odd_seed_lift {d e : ℕ} (he : Odd e) (hd : d ∣ e) :
    1+5^d ∣ 1+5^e := by
  obtain ⟨k,hk⟩ := hd
  have odd_k := (Nat.odd_mul.mp (hk ▸ he)).2
  rw [hk,pow_mul]
  simpa only [one_pow] using odd_k.nat_add_dvd_pow_add_pow 1 (5^d)

private theorem bad_chain_fortyThree {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (he : Odd (n.factorization 5)) : ¬ 43 ∣ n.factorization 5 := by
  intro hd
  have lift := odd_seed_lift he hd
  obtain ⟨hP,_,E⟩ := setup hn hs
  obtain ⟨_, _, uniq, _, _, _, seed, _⟩ := facts hP (hK5 (n.factorization 5)) E
  have hp := seed 1549 (by decide +kernel) (by decide) (by decide)
    ((by decide +kernel : 1549 ∣ 1+5^43).trans lift)
  have hq := seed 9547 (by decide +kernel) (by decide) (by decide)
    ((by decide +kernel : 9547 ∣ 1+5^43).trans lift)
  have eq := uniq 31 (by decide) (by decide) (by decide) 1549 hp 9547 hq (by decide) (by decide)
  omega

private theorem bad_chain_oneHundredNinetyNine {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (he : Odd (n.factorization 5)) : ¬ 199 ∣ n.factorization 5 := by
  intro hd
  have lift := odd_seed_lift he hd
  obtain ⟨hP,_,E⟩ := setup hn hs
  obtain ⟨steps, _, _, _, _, _, seed, excl⟩ := facts hP (hK5 (n.factorization 5)) E
  have hp := seed 2389 (by decide +kernel) (by decide) (by decide)
    ((by decide +kernel : 2389 ∣ 1+5^199).trans lift)
  have hq := steps 239 (by decide) (by decide) (by decide) 2389 hp (by decide)
  exact excl 3 (by decide) (by decide) (by decide)
    ((by decide +kernel : 3 ∣ 1+5^199).trans lift) 239 hq (by decide)

-- Candidate factors from the Cunningham Project table, certified by division.
private def residueWitness : ℕ → ℕ
  | 61 => 9029
  | 73 => 63554310563
  | 79 => 18251687
  | 97 => 261707
  | 109 => 19403
  | 127 => 509
  | 139 => 417786018853823
  | 151 => 43367201
  | 157 => 223975620462535382927
  | 163 => 1981740926993660561
  | 181 => 28961
  | 193 => 1046447
  | 211 => 22144561409
  | 223 => 1588248792798900263
  | _ => 1

private theorem prime_range : ∀ r : Fin 229, r.val.Prime → r.val%3=1 →
    r.val ∈ ({7,13,19,31,37} : Finset ℕ) ∨ r.val = 43 ∨ r.val = 67 ∨
    r.val = 103 ∨ r.val = 199 ∨
    (residueWitness r.val % 3 = 2 ∧ residueWitness r.val ∣ (1+5^r.val)/6) := by
  decide +kernel

/-- The odd five exponent has no prime divisor below 229 other than 67
or 103. This theorem uses only small verification and direct seed
divisibility, leaving the two large-prime certificates to the paper notes. -/
theorem five_exponent_small_prime_alternatives {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (he : Odd (n.factorization 5))
    (hsmall : ∀ p ∈ ({7,13,19,31,37} : Finset ℕ), ¬ p ∣ n.factorization 5)
    (hr : r.Prime) (hd : r ∣ n.factorization 5) : r = 67 ∨ r = 103 ∨ 229 ≤ r := by
  by_cases hlt : r < 229
  swap
  · exact Or.inr (Or.inr (by omega))
  have rem := five_exponent_divisor_one_mod_three hn hs he hd
  have hc := prime_range ⟨r,hlt⟩ hr rem
  change r ∈ ({7,13,19,31,37} : Finset ℕ) ∨ r=43 ∨ r=67 ∨ r=103 ∨ r=199 ∨
    (residueWitness r % 3 = 2 ∧ residueWitness r ∣ (1+5^r)/6) at hc
  rcases hc with h | rfl | rfl | rfl | rfl | ⟨hres,hdiv⟩
  · exact (hsmall _ h hd).elim
  · exact (bad_chain_fortyThree hn hs he hd).elim
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact (bad_chain_oneHundredNinetyNine hn hs he hd).elim
  · obtain ⟨m,hm,hn3⟩ := clean_odd_five_seed hn hs he hd
    have eq : (1+5^r)/6=m := by rw [hm]; omega
    rw [eq] at hdiv
    have := hn3 _ hdiv
    omega

#print axioms five_exponent_divisor_one_mod_three
#print axioms five_exponent_small_prime_alternatives

end OddFiveExponent
