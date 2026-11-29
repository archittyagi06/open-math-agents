import Mathlib.NumberTheory.LucasPrimality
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

/- The certified radix-256 power routine is from @MechaNuggan's PR #64769.
The Cunningham Project table supplies candidate factors of the odd-exponent seeds. -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem lucas_of_factors {n a f : ℕ} (hn : 1<n) (L : List ℕ)
    (hL : L.prod = n-1) (hp : ∀ q ∈ L, q.Prime) (hf : n-1 < 256^f)
    (ha : powMod n f a (n-1) = 1)
    (hall : L.all (fun q => decide (powMod n f a ((n-1)/q) ≠ 1)) = true) : n.Prime := by
  have one : 1 % n = 1 := Nat.mod_eq_of_lt hn
  apply lucas_primality n (a : ZMod n)
  · have val : a ^ (n-1) % n = 1 % n := by
      rw [one, ← powMod_eq n f a _ hf]
      exact ha
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' (a^(n-1)) 1 n).mpr val
  · intro q hq hqd he
    have inL (L' : List ℕ) (h' : ∀ r ∈ L', r.Prime) (hqd' : q ∣ L'.prod) : q ∈ L' := by
      induction L' with
      | nil => exact (hq.not_dvd_one hqd').elim
      | cons r t ih =>
        rw [List.prod_cons] at hqd'
        rcases hq.dvd_mul.mp hqd' with h | h
        · exact List.mem_cons.mpr (Or.inl
            ((Nat.prime_dvd_prime_iff_eq hq (h' r (by simp))).mp h))
        · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => h' r (by simp [hr])) h))
    have hd := inL L hp (hL ▸ hqd)
    have nh := decide_eq_true_eq.mp (List.all_eq_true.mp hall q hd)
    have hZ : ((a^((n-1)/q) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
      simpa only [Nat.cast_pow, Nat.cast_one] using he
    have val := (ZMod.natCast_eq_natCast_iff' (a^((n-1)/q)) 1 n).mp hZ
    have fuel := (Nat.div_le_self (n-1) q).trans_lt hf
    exact nh ((powMod_eq n f a _ fuel).trans (val.trans one))

private theorem prime_595123 : Nat.Prime 595123 := by
  apply lucas_of_factors (a := 2) (f := 3) (by decide) [2, 3, 11, 71, 127] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_12207031 : Nat.Prime 12207031 := by
  apply lucas_of_factors (a := 6) (f := 3) (by decide) [2, 3, 5, 11, 71, 521] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_190771747 : Nat.Prime 190771747 := by
  apply lucas_of_factors (a := 2) (f := 4) (by decide) [2, 3, 11, 11, 71, 3701] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_5855734783 : Nat.Prime 5855734783 := by
  apply lucas_of_factors (a := 3) (f := 5) (by decide) [2, 3, 3, 3, 3, 3, 3, 103, 38993] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_386478495679 : Nat.Prime 386478495679 := by
  apply lucas_of_factors (a := 3) (f := 5) (by decide) [2, 3, 11, 5855734783] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact prime_5855734783

private theorem prime_11293772630057337854244300009061892827351888021 : Nat.Prime 11293772630057337854244300009061892827351888021 := by
  apply lucas_of_factors (a := 2) (f := 20) (by decide) [2, 2, 3, 5, 7, 23, 31, 67, 199, 5281, 595123, 12207031, 190771747, 386478495679] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact prime_595123
  · exact prime_12207031
  · exact prime_190771747
  · exact prime_386478495679

private theorem prime_90271 : Nat.Prime 90271 := by
  apply lucas_of_factors (a := 3) (f := 3) (by decide) [2, 3, 3, 5, 17, 59] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_317731 : Nat.Prime 317731 := by
  apply lucas_of_factors (a := 2) (f := 3) (by decide) [2, 3, 5, 7, 17, 89] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_528667 : Nat.Prime 528667 := by
  apply lucas_of_factors (a := 3) (f := 3) (by decide) [2, 3, 17, 71, 73] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_41540861 : Nat.Prime 41540861 := by
  apply lucas_of_factors (a := 2) (f := 4) (by decide) [2, 2, 5, 17, 17, 7187] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_466344409 : Nat.Prime 466344409 := by
  apply lucas_of_factors (a := 7) (f := 4) (by decide) [2, 2, 2, 3, 17, 31, 36871] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_60119016343 : Nat.Prime 60119016343 := by
  apply lucas_of_factors (a := 3) (f := 5) (by decide) [2, 3, 7, 11, 17, 17, 193, 2333] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_244781 : Nat.Prime 244781 := by
  apply lucas_of_factors (a := 2) (f := 3) (by decide) [2, 2, 5, 12239] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_9301679 : Nat.Prime 9301679 := by
  apply lucas_of_factors (a := 7) (f := 3) (by decide) [2, 19, 244781] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact prime_244781

private theorem prime_654652168021 : Nat.Prime 654652168021 := by
  apply lucas_of_factors (a := 6) (f := 5) (by decide) [2, 2, 3, 3, 5, 17, 23, 9301679] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact prime_9301679

private theorem prime_164346021921044126127443451100580464515251340647713125993808110555013021 : Nat.Prime 164346021921044126127443451100580464515251340647713125993808110555013021 := by
  apply lucas_of_factors (a := 2) (f := 30) (by decide) [2, 2, 3, 5, 7, 31, 103, 409, 3061, 8467, 90271, 317731, 528667, 41540861, 466344409, 60119016343, 654652168021] (by decide +kernel) ?_
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact prime_90271
  · exact prime_317731
  · exact prime_528667
  · exact prime_41540861
  · exact prime_466344409
  · exact prime_60119016343
  · exact prime_654652168021

/-- The Cunningham prime of the 67-index seed has the successor chain
7717 → 17 → 3, independent of the binary component. -/
theorem not_sixtySeven_dvd_five_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (he : Odd (n.factorization 5)) : ¬ 67 ∣ n.factorization 5 := by
  intro hd
  obtain ⟨w,hw⟩ := hd
  have wh : Odd w := (Nat.odd_mul.mp (hw ▸ he)).2
  have lift : 1+5^67 ∣ 1+5^n.factorization 5 := by
    rw [hw,pow_mul]
    simpa only [one_pow] using wh.nat_add_dvd_pow_add_pow 1 (5^67)
  obtain ⟨hP,_,E⟩ := setup hn hs
  obtain ⟨steps, _, _, _, _, _, seed, excl⟩ := facts hP (hK5 (n.factorization 5)) E
  let q : ℕ := 11293772630057337854244300009061892827351888021
  have hq := seed q prime_11293772630057337854244300009061892827351888021
    (by decide) (by decide) ((by decide +kernel : q ∣ 1+5^67).trans lift)
  have ha := steps 7717 (by decide +kernel) (by decide) (by decide) q hq (by decide +kernel)
  have hb := steps 17 (by decide) (by decide) (by decide) 7717 ha (by decide)
  exact excl 3 (by decide) (by decide) (by decide)
    ((by decide : 3 ∣ 1+5^67).trans lift) 17 hb (by decide)

theorem not_oneHundredThree_dvd_five_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (he : Odd (n.factorization 5)) : ¬ 103 ∣ n.factorization 5 := by
  intro hd
  obtain ⟨w,hw⟩ := hd
  have wh : Odd w := (Nat.odd_mul.mp (hw ▸ he)).2
  have lift : 1+5^103 ∣ 1+5^n.factorization 5 := by
    rw [hw,pow_mul]
    simpa only [one_pow] using wh.nat_add_dvd_pow_add_pow 1 (5^103)
  obtain ⟨hP,_,E⟩ := setup hn hs
  obtain ⟨steps, _, _, _, _, _, seed, excl⟩ := facts hP (hK5 (n.factorization 5)) E
  let q : ℕ := 164346021921044126127443451100580464515251340647713125993808110555013021
  have hq := seed q prime_164346021921044126127443451100580464515251340647713125993808110555013021
    (by decide) (by decide) ((by decide +kernel : q ∣ 1+5^103).trans lift)
  have ha := steps 11 (by decide) (by decide) (by decide) q hq (by decide +kernel)
  exact excl 3 (by decide) (by decide) (by decide)
    ((by decide : 3 ∣ 1+5^103).trans lift) 11 ha (by decide)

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

/-- The odd five exponent in the large-exponent branch has no prime
divisor below 229. The exclusions at 67 and 103 use explicit Lucas
certificates and successor chains from the Cunningham factors. -/
theorem prime_divisor_five_exponent_ge_229 {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (he : Odd (n.factorization 5))
    (hsmall : ∀ p ∈ ({7,13,19,31,37} : Finset ℕ), ¬ p ∣ n.factorization 5)
    (hr : r.Prime) (hd : r ∣ n.factorization 5) : 229 ≤ r := by
  by_contra! hlt
  have rem := five_exponent_divisor_one_mod_three hn hs he hd
  have hc := prime_range ⟨r,hlt⟩ hr rem
  change r ∈ ({7,13,19,31,37} : Finset ℕ) ∨ r=43 ∨ r=67 ∨ r=103 ∨ r=199 ∨
    (residueWitness r % 3 = 2 ∧ residueWitness r ∣ (1+5^r)/6) at hc
  rcases hc with h | rfl | rfl | rfl | rfl | ⟨hres,hdiv⟩
  · exact hsmall _ h hd
  · exact bad_chain_fortyThree hn hs he hd
  · exact not_sixtySeven_dvd_five_exponent hn hs he hd
  · exact not_oneHundredThree_dvd_five_exponent hn hs he hd
  · exact bad_chain_oneHundredNinetyNine hn hs he hd
  · obtain ⟨m,hm,hn3⟩ := clean_odd_five_seed hn hs he hd
    have eq : (1+5^r)/6=m := by rw [hm]; omega
    rw [eq] at hdiv
    have := hn3 _ hdiv
    omega

#print axioms five_exponent_divisor_one_mod_three
#print axioms not_sixtySeven_dvd_five_exponent
#print axioms prime_divisor_five_exponent_ge_229

end OddFiveExponent
