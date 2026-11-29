import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-! The large-supplier bound after removing the forced 13-to-7 chain.
The tail and Graham table are adapted from the merged proof of H3 of PR #49591. -/

namespace OMA.GrahamTailLarge

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open Finset

theorem smoothStrip {L : Finset ℕ} {v J : ℕ} (hJ : 4 ≤ v * 5^J)
    (form : ∀ q ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ J ≤ j ∧ q+1 = 2^k * (v * 5^j)) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((v : ℚ)*5^J) / ((v : ℚ)*5^J-3) := by
  classical
  choose! K I spec using form
  have big (q) (hq : q ∈ L) : 4 ≤ v * 5 ^ I q :=
    hJ.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right (by decide) (spec q hq).2.1))
  rw [← Finset.prod_fiberwise_of_maps_to (g := I) (t := L.image I)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have fiber (j) (hj : j ∈ L.image I) :
      ∏ q ∈ L.filter (fun q => I q = j), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ((v : ℚ)*5^j) / ((v : ℚ)*5^j-2) := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj
    have est := fiber_bound (u := v * 5^I q) (by have := big q hq; omega)
      (L.filter (fun p => I p = I q)) (fun p hp => by
        obtain ⟨hpL,he⟩ := Finset.mem_filter.mp hp
        exact ⟨K p,(spec p hpL).1, he ▸ (spec p hpL).2.2⟩)
    simpa using est
  apply (Finset.prod_le_prod (fun j hj => Finset.prod_nonneg fun q hq => ?_) fiber).trans
  · have hg := geom_bound (z := 5) (c := 2) (v := v) (by decide) _ (L.image I) J rfl hJ
      (fun j hj => by obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hj; exact (spec q hq).2.1)
    norm_num at hg ⊢
    exact hg
  · have hqL := (Finset.mem_filter.mp hq).1
    have h1 := spec q hqL
    have h2 := big q hqL
    have h3 : 1 ≤ 2^K q := Nat.one_le_pow _ _ (by decide)
    have h4 := Nat.mul_le_mul_right (v*5^I q) h3
    exact B_nonneg (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem smallSmooth {q k j : ℕ} (hq : q.Prime) (_h5 : q ≠ 5) (_hk : 1 ≤ k)
    (hk' : k ≤ 13) (hj : j < 7) (he : q+1 = 2^k*5^j) : q ∈ ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999} : Finset ℕ) := by
  let listed : List ℕ := [3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999]
  let witnesses : List ℕ := [2,3,7,11,17,19,23,29,31,79,263,719,2411,7937]
  have cert : ∀ k : Fin 14, ∀ j : Fin 7,
      let p := 2^k.val*5^j.val-1
      p ∈ listed ∨ p ≤ 1 ∨ witnesses.any (fun r => 1 < r && r < p && p % r == 0) := by
    decide +kernel
  have eq : 2^k*5^j-1 = q := by omega
  have h := cert ⟨k,by omega⟩ ⟨j,hj⟩
  change 2^k*5^j-1 ∈ listed ∨ _ at h
  simp only [eq] at h
  rcases h with h|h|h
  · simpa only [listed, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
      Finset.mem_singleton] using h
  · have := hq.two_le; omega
  · obtain ⟨r,_,hr⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hr
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hr.2) with h | h <;> omega

theorem headTail {P L : Finset ℕ} (hLP : L ⊆ P)
    (hp : ∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ q ≠ 5)
    (form : ∀ q ∈ L, ∃ k j : ℕ, 1 ≤ k ∧ q+1 = 2^k * 5^j)
    (β : ℕ → ℚ) (hb : ∀ q ∈ L, 1 ≤ β q ∧ β q ≤ (((q : ℚ) + 1) / ((q : ℚ) - 1)))
    (hall : ∀ q ∈ ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999} : Finset ℕ), 1 ≤ β q) :
    ∏ q ∈ L, β q ≤ (∏ q ∈ ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999} : Finset ℕ).filter (· ∈ P), β q) * (8192/8189) * (78125/78122) := by
  classical
  choose! K I spec using form
  let A := L.filter (fun q => I q < 7)
  let B := A.filter (fun q => K q ≤ 13)
  have bh : B ⊆ ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999} : Finset ℕ).filter (· ∈ P) := by
    intro q hq
    obtain ⟨ha,hk⟩ := Finset.mem_filter.mp (show q ∈ A.filter _ from hq)
    obtain ⟨hl,hj⟩ := Finset.mem_filter.mp (show q ∈ L.filter _ from ha)
    exact Finset.mem_filter.mpr ⟨smallSmooth (hp q hl).1 (hp q hl).2.2
      (spec q hl).1 hk hj (spec q hl).2,(hLP hl)⟩
  have bEst := Finset.prod_le_prod_of_subset_of_one_le (f := β) bh
    (fun q hq => zero_le_one.trans (hall q (Finset.mem_filter.mp (bh hq)).1))
    (fun q hq _ => hall q (Finset.mem_filter.mp hq).1)
  have est {T : Finset ℕ} (hT : T ⊆ L) : ∏ q ∈ T, β q ≤ ∏ q ∈ T, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_le_prod (fun q hq => (zero_le_one.trans (hb q (hT hq)).1)) (fun q hq => (hb q (hT hq)).2)
  have stripK : ∏ q ∈ A.filter (fun q => ¬ K q ≤ 13), β q ≤ 8192/8189 := by
    apply (est ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans
    have h := smoothStrip (L := A.filter (fun q => ¬ K q ≤ 13)) (v:=8192) (J:=0) (by decide)
      (fun q hq => by
        obtain ⟨ha,hk⟩ := Finset.mem_filter.mp hq
        have hl := (Finset.mem_filter.mp (show q ∈ L.filter _ from ha)).1
        refine ⟨K q-13,I q,by omega,Nat.zero_le _,?_⟩
        rw [(spec q hl).2]
        have ek : K q = (K q - 13) + 13 := by omega
        conv_lhs => rw [ek, pow_add]
        ring)
    norm_num at h ⊢
    exact h
  have stripJ : ∏ q ∈ L.filter (fun q => ¬ I q < 7), β q ≤ 78125/78122 := by
    apply (est (Finset.filter_subset _ _)).trans
    have h := smoothStrip (L := L.filter (fun q => ¬ I q < 7)) (v:=1) (J:=7) (by decide)
      (fun q hq => by
        obtain ⟨hl,hj⟩ := Finset.mem_filter.mp hq
        exact ⟨K q,I q,(spec q hl).1,by omega,by simpa using (spec q hl).2⟩)
    norm_num at h ⊢
    exact h
  have nn {T : Finset ℕ} (hT : T ⊆ L) : 0 ≤ ∏ q ∈ T, β q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (hb q (hT hq)).1
  have headnn : 0 ≤ ∏ q ∈ ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999} : Finset ℕ).filter (· ∈ P), β q :=
    Finset.prod_nonneg fun q hq => zero_le_one.trans (hall q (Finset.mem_filter.mp hq).1)
  have s1 := Finset.prod_filter_mul_prod_filter_not L (fun q => I q < 7) β
  have s2 := Finset.prod_filter_mul_prod_filter_not A (fun q => K q ≤ 13) β
  change (∏ q ∈ B, β q) * _ = ∏ q ∈ A, β q at s2
  change (∏ q ∈ A, β q) * _ = _ at s1
  rw [← s1, ← s2]
  exact mul_le_mul (mul_le_mul bEst stripK (nn ((Finset.filter_subset _ _).trans
    (Finset.filter_subset _ _))) headnn) stripJ (nn (Finset.filter_subset _ _)) (by positivity)

end OMA.GrahamTailLarge

namespace OMA.EvenFiveTighter

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen one_add_le_B B_anti two_mul_le two_pow_mul_pow_of_odd_primes_eq
    facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem terminal_pair_has_small_three_supplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (he : 6 ≤ n.factorization 5) (ha : 12 ≤ padicValNat 2 n)
    (h7 : 7 ∣ n) (h13 : 13 ∣ n) (h13source : 13 ∣ 1+5^n.factorization 5)
    (far : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ n → 3 ∣ p+1 → 271 ≤ p) :
    103 ∣ n := by
  by_contra missing
  let a := padicValNat 2 n
  let e := n.factorization 5
  let P₀ := (n.primeFactors.erase 2).filter fun q => ¬ q ∈ ({5}:Finset ℕ)
  let P := P₀ \ {7,13}
  obtain ⟨hP₀, h5₀, E₀⟩ := setup hn hs
  change (∀ p ∈ P₀, p.Prime ∧ p ≠ 2) at hP₀
  change 5 ∉ P₀ at h5₀
  change (2^a + 1) * (1 + 5^e) * ∏ p ∈ P₀, (p+1) =
    2^(a+1) * 5^e * ∏ p ∈ P₀, p at E₀
  have inc : ({7,13} : Finset ℕ) ⊆ P₀ := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, h7, hn.2.ne'⟩⟩, by decide⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, h13, hn.2.ne'⟩⟩, by decide⟩
  have sub : P ⊆ P₀ := Finset.sdiff_subset
  have hP (p : ℕ) (hp : p ∈ P) := hP₀ p (sub hp)
  have h5 : 5 ∉ P := fun h => h5₀ (sub h)
  have h7not : 7 ∉ P := by simp [P]
  have h13not : 13 ∉ P := by simp [P]
  obtain ⟨J, hJ⟩ := h13source
  change 1+5^e = 13*J at hJ
  have E : (2^a+1) * (16*J) * (∏ p ∈ P, (p+1)) =
    2^(a+1)*5^e*(∏ p ∈ P, p) := by
    rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) inc,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) inc] at E₀
    change (2^a+1)*(1+5^e)*((∏ p ∈ P, (p+1))*112) =
      2^(a+1)*5^e*((∏ p ∈ P,p)*91) at E₀
    rw [hJ] at E₀
    nlinarith only [E₀]
  have distance {p : ℕ} (hp : p ∈ P) (hd : 3 ∣ p+1) : 271 ≤ p := by
    have hm := Finset.mem_filter.mp (sub hp)
    exact far p (hP p hp).1 (hP p hp).2 (fun h => h5 (h ▸ hp))
      (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hm.1)) hd
  have residue {p : ℕ} (hp : p ∈ P) (np : p ≠ 3) (hn3 : ¬ 3 ∣ p+1) : p%3=1 := by
    have h0 : ¬ 3 ∣ p := fun h => np ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h).symm
    omega
  let R : List ℕ := [3,7,13,19,31,37,61,73,79,127,157,181,199,313,397,487,499,853,997,1021,1249,1279,1447,1459,1777,1993,1999,2503,2539,2557,2917,4999,5077,5113,5119,6823]
  let A : Finset ℕ := {3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,199999,799999}
  let W := fun q : ℕ => ((q:ℚ)+1)/(q-1)
  let u := fun q : ℕ => 1+1/(q:ℚ)
  let entries : List (ℕ × ℚ) := [(3,(4/3)*(272/270)),(7,19351/15625),(13,135457/125000),(19,548617/500000),(31,32861/31250),(37,260593/250000),(61,1018691/1000000),(73,1014941/1000000),(79,255719/250000),(127,252131/250000),(157,101009/100000),(181,251563/250000),(199,12599/12500),(313,1003697/1000000),(397,3134/3125),(487,50113/50000),(499,501793/500000),(853,1001357/1000000),(997,500789/500000),(1021,40049/40000),(1249,1000881/1000000),(1279,50071/50000),(1447,1000723/1000000),(1459,200209/200000),(1777,250161/250000),(1993,500287/500000),(1999,500313/500000),(2503,2001/2000),(2539,1000607/1000000),(2557,1000637/1000000),(2917,1000359/1000000),(4999,1000211/1000000),(5077,1000213/1000000),(5113,200049/200000),(5119,500103/500000),(6823,125023/125000)]
  let b := fun q : ℕ => if q ∈ R then (entries.lookup q).getD 1 else W q
  have rows : ∀ q ∈ R, u q ≤ b q ∧ b q ≤ W q := by
    decide +kernel
  have weights {q : ℕ} (hq : 2 ≤ q) : u q ≤ b q ∧ b q ≤ W q := by
    by_cases h : q ∈ R
    · exact rows q h
    · simpa only [b, if_neg h] using And.intro (one_add_le_B hq) (le_refl (W q))
  let caps : List (ℕ × ℕ) := [(3,2),(7,8),(13,26),(19,8),(31,8),(37,8),(61,20),(73,26),(79,8),(127,26),(157,8),(181,20),(199,8),(313,14),(397,20),(487,26),(499,8),(853,14),(997,8),(1021,14),(1249,26),(1279,8),(1447,50),(1459,8),(1777,20),(1993,20),(1999,14),(2503,14),(2539,8),(2557,8),(2917,50),(4999,44),(5077,32),(5113,14),(5119,44),(6823,14)]
  let cap := fun q : ℕ => (caps.lookup q).getD 51
  let witnesses : List ℕ := [5,7,11,13,17,19,23,29,31,37,43,47,59,97,107,149,227,269,347]
  have limits : ∀ q ∈ R, 2 ≤ cap q ∧ cap q ≤ 51 := by decide +kernel
  have child_res : ∀ c ∈ R, c ≠ 3 → c%3=1 := by decide +kernel
  have isolated : u 3 * W 271 ≤ b 3 := by decide +kernel
  have edges : ∀ q ∈ R, q ≠ 3 →
      u q * W (cap q*q-1) ≤ b q ∧
      ∀ i : Fin 9, 6*i.val+2 < cap q →
        let p := q*(6*i.val+2)-1
        p=103 ∨ u q * b p ≤ b q ∨ witnesses.any (fun d => 1 < d && d < p && p % d == 0) := by
    decide +kernel
  have hall : ∀ q ∈ A, 1 ≤ b q := by
    decide +kernel
  have num :
      ((4097/4096)*(10001/10000)*(16/13):ℚ) *
        (((∏ q ∈ A.erase 7, b q)*(8192/8189))*(78125/78122)) < 2 := by
    decide +kernel
  have edge {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p+1)
      (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({5} : Finset ℕ) → r ∣ p+1 → c ≤ r)
      (hne : b c ≠ W c) : u c * b p ≤ b c := by
    have inc : c ∈ R := by by_contra h; exact hne (by simp [b,h])
    by_cases c3 : c = 3
    · subst c
      have dist := distance hp hd
      have w := (weights (hP p hp).1.two_le).2.trans (B_anti (by decide : 2 ≤ 271) dist)
      exact (mul_le_mul_of_nonneg_left w (by norm_num [u] : 0 ≤ u 3)).trans isolated
    have nc : c ≠ 3 := c3
    have cp := (hP c hc).1
    have pp := (hP p hp).1
    have dbl := two_mul_le cp (hP c hc).2 pp (hP p hp).2 hd
    have np : p ≠ 3 := by intro h; have := cp.two_le; have := (hP c hc).2; omega
    obtain ⟨k,hk⟩ := hd
    have u0 : 0 ≤ u c := by dsimp [u]; positivity
    have hcap := limits c inc
    by_cases high : cap c ≤ k
    · have big : cap c*c-1 ≤ p := by
        have := Nat.mul_le_mul_left c high
        rw [Nat.mul_comm (cap c) c]
        omega
      have hcc : 2 ≤ cap c*c-1 := by
        have step := Nat.mul_le_mul (show 2 ≤ cap c from hcap.1) cp.two_le
        omega
      have hw := (weights pp.two_le).2.trans (B_anti hcc big)
      exact (mul_le_mul_of_nonneg_left hw u0).trans (edges c inc nc).1
    · have k2 : 2 ≤ k := by
        by_contra! small
        have := Nat.mul_le_mul_left c (show k ≤ 1 by omega)
        simp only [Nat.mul_one] at this
        have := cp.two_le
        omega
      have np3 : ¬ 3 ∣ p+1 := by
        intro h
        have le3 := hmin 3 (by decide) (by decide) (by decide) h
        have ge2 := cp.two_le
        have ne2 := (hP c hc).2
        omega
      have pr := residue hp np np3
      have cr := child_res c inc nc
      have eq : c*k-1=p := by omega
      have q2 := (hP c hc).1.odd_of_ne_two (hP c hc).2
      have p2 := (hP p hp).1.odd_of_ne_two (hP p hp).2
      have hpar := congrArg (fun z : ℕ => z%2) hk
      have hmod := congrArg (fun z : ℕ => z%3) hk
      change (p+1)%2=(c*k)%2 at hpar
      change (p+1)%3=(c*k)%3 at hmod
      rw [Nat.add_mod, Nat.mul_mod, Nat.odd_iff.mp p2, Nat.odd_iff.mp q2] at hpar
      rw [Nat.add_mod, Nat.mul_mod, pr, cr] at hmod
      simp at hpar hmod
      have ik : k = 6*((k-2)/6)+2 := by omega
      let i : Fin 9 := ⟨(k-2)/6, by omega⟩
      have ie : 6*i.val+2=k := ik.symm
      have ed := (edges c inc nc).2 i (by rw [ie]; omega)
      simp only [ie, eq] at ed
      rcases ed with hit | done_edge | witness
      · exact False.elim (missing (hit ▸ Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (sub hp)).1)))
      · exact done_edge
      · obtain ⟨d,_,hd⟩ := List.any_eq_true.mp witness
        simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hd
        rcases (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero hd.2) with h | h <;> omega
  obtain ⟨L,hLP,leaves,hmain⟩ := master_gen hP (hK5 e) (by positivity) E b
    (fun p hp => weights (hP p hp).1.two_le)
    (fun p hp c hc hd hmin hne => edge hp hc hd hmin hne)
  have shape (q : ℕ) (hq : q ∈ L) : ∃ i j : ℕ, 1 ≤ i ∧ q+1 = 2^i*5^j := by
    have hp := hP q (hLP hq)
    obtain ⟨i,j,eq⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=5) (by omega)
      (fun c hc h2 hd => Finset.mem_singleton.mp (leaves q hq c hc h2 hd))
    refine ⟨i,j,?_,eq⟩
    by_contra! h
    have iz : i=0 := by omega
    rw [iz, pow_zero, one_mul] at eq
    have odd5 := (by decide : Odd (5:ℕ)).pow (n:=j)
    rw [← eq] at odd5
    have := Nat.odd_iff.mp (hp.1.odd_of_ne_two hp.2)
    have := Nat.odd_iff.mp odd5
    omega
  have b1 {q : ℕ} (hq : q ∈ P) : 1 ≤ b q :=
    (show 1 ≤ u q from le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(q:ℚ))).trans (weights (hP q hq).1.two_le).1
  have bound := GrahamTailLarge.headTail hLP
    (fun q h => ⟨(hP q (hLP h)).1,(hP q (hLP h)).2,fun heq => h5 (heq ▸ hLP h)⟩)
    shape b (fun q h => ⟨b1 (hLP h),(weights (hP q (hLP h)).1.two_le).2⟩) hall
  have two : 1+1/(2:ℚ)^a ≤ 4097/4096 := by
    have lim : (4096:ℚ) ≤ 2^a := pow_le_pow_right₀ (a:=(2:ℚ)) (by norm_num) ha
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<4096) lim]
  have five₀ : ((1+5^e : ℕ) : ℚ) / ((5^e : ℕ) : ℚ) ≤ 10001/10000 := by
    have lim := Nat.pow_le_pow_right (by decide : 0<5) (show 6 ≤ e from he)
    have lim' : (10000:ℚ) ≤ (5^e : ℕ) := by exact_mod_cast (show 10000 ≤ 5^e by norm_num at lim; omega)
    push_cast at lim' ⊢
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have five : ((16*J : ℕ) : ℚ) / ((5^e : ℕ) : ℚ) ≤ (10001/10000)*(16/13) := by
    have eq : ((16*J : ℕ) : ℚ) / ((5^e : ℕ) : ℚ) =
      (((1+5^e : ℕ) : ℚ) / ((5^e : ℕ) : ℚ)) * (16/13) := by
      push_cast
      rw [show (1 : ℚ) + 5^e = 13*(J:ℚ) by exact_mod_cast hJ]
      ring
    rw [eq]
    exact mul_le_mul_of_nonneg_right five₀ (by norm_num)
  have nn : 0 ≤ ∏ q ∈ L, b q := Finset.prod_nonneg fun q h => zero_le_one.trans (b1 (hLP h))
  have need := hmain.trans (mul_le_mul (mul_le_mul two five (by positivity) (by norm_num))
    bound nn (by norm_num))
  have filt : A.filter (· ∈ P) ⊆ A.erase 7 := by
    intro q h
    obtain ⟨hq, hqp⟩ := Finset.mem_filter.mp h
    exact Finset.mem_erase.mpr ⟨fun he => h7not (he ▸ hqp), hq⟩
  have drop : ∏ q ∈ A.filter (· ∈ P), b q ≤ ∏ q ∈ A.erase 7, b q :=
    Finset.prod_le_prod_of_subset_of_one_le filt
      (fun q hq => zero_le_one.trans (hall q (Finset.mem_filter.mp hq).1))
      (fun q hq _ => hall q (Finset.mem_of_mem_erase hq))
  change 2 ≤ ((4097/4096)*((10001/10000)*(16/13)):ℚ)*
    (((∏ q ∈ A.filter (· ∈ P), b q)*(8192/8189))*(78125/78122)) at need
  linarith

private theorem candidates : ∀ q : Fin 271,
    q.val.Prime → q.val ≠ 2 → q.val ≠ 5 → 3 ∣ q.val+1 →
    ¬ 7 ∣ q.val+1 → ¬ 9 ∣ q.val+1 → ¬ 13 ∣ q.val+1 →
    (∀ r : Fin 271, r.val.Prime → 5 < r.val → 3 ∣ r.val+1 → ¬ r.val ∣ q.val+1) →
    q.val = 257 ∨ q.val ∈ ({11,23,29,47,59,113,149,191,227,239} : Finset ℕ) := by
  decide +kernel

/-- For an exponent at five congruent to two modulo four, the forced
13-to-7 chain leaves only ten candidates for the simple source of three. -/
theorem repeated_five_small_three_supplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5)
    (he : 6 ≤ n.factorization 5) (ha : 12 ≤ padicValNat 2 n)
    (he4 : n.factorization 5 % 4 = 2) :
    ∃ q ∈ ({11,23,29,47,59,113,149,191,227,239} : Finset ℕ), q ∣ n := by
  let P := (n.primeFactors.erase 2).filter fun q => ¬ q ∈ ({5}:Finset ℕ)
  obtain ⟨hP, _, E⟩ := setup hn hs
  change (∀ p ∈ P, p.Prime ∧ p ≠ 2) at hP
  have mk_mem {q : ℕ} (hp : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5) (hd : q ∣ n) : q ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,
      Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩⟩, by simpa using h5⟩
  have hdvd {q : ℕ} (hq : q ∈ P) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
  have hcore : 13 ∣ 1 + 5 ^ n.factorization 5 :=
    (by decide : 13 ∣ 1 + 5 ^ 2).trans (one_add_pow_dvd_of_odd_mul (z := 5) he4)
  obtain ⟨hmem, _, huniq, _, _, hsq, hcore_mem, hexcl⟩ :=
    facts hP (hK5 (n.factorization 5)) E
  have h13 := hcore_mem 13 (by decide) (by decide) (by decide) hcore
  have h7 := hmem 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  have h103 : ¬ 103 ∣ n := fun h => hexcl 13 (by decide) (by decide) (by decide) hcore
    103 (mk_mem (by decide) (by decide) (by decide) h) (by decide)
  have small : ¬ ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ n → 3 ∣ p+1 → 271 ≤ p :=
    fun h => h103 (terminal_pair_has_small_three_supplier hn hs he ha (hdvd h7) (hdvd h13) hcore h)
  push_neg at small
  obtain ⟨q, hq, hq2, hq5, hqd, hq3, hqbound⟩ := small
  have hqP := mk_mem hq hq2 hq5 hqd
  have hn7 : ¬ 7 ∣ q+1 := by
    intro h
    have heq := huniq 7 (by decide) (by decide) (by decide) q hqP 13 h13 h (by decide)
    subst q
    norm_num at hq3
  have hn9 : ¬ 9 ∣ q+1 := hsq 3 (by decide) (by decide) (by decide) q hqP
  have hn13 := hexcl 13 (by decide) (by decide) (by decide) hcore q hqP
  have no_other (r : Fin 271) (hr : r.val.Prime) (hr5 : 5 < r.val) (hr3 : 3 ∣ r.val+1) :
      ¬ r.val ∣ q+1 := by
    intro h
    have hrP := hmem r.val hr (by omega) (by simpa using (show r.val ≠ 5 by omega)) q hqP h
    have heq := huniq 3 (by decide) (by decide) (by decide) r.val hrP q hqP hr3 hq3
    have hqq : q ∣ q+1 := heq ▸ h
    have := Nat.dvd_sub hqq (dvd_refl q)
    norm_num at this
    have lo := hq.two_le
    omega
  rcases candidates ⟨q, hqbound⟩ hq hq2 hq5 hq3 hn7 hn9 hn13 no_other with heq | h
  · change q = 257 at heq
    subst q
    have h43 := hmem 43 (by decide) (by decide) (by decide) 257 hqP (by decide)
    have h11 := hmem 11 (by decide) (by decide) (by decide) 43 h43 (by decide)
    have absurd := huniq 3 (by decide) (by decide) (by decide) 11 h11 257 hqP
      (by decide) (by decide)
    omega
  · exact ⟨q,h,hqd⟩

#print axioms terminal_pair_has_small_three_supplier
#print axioms repeated_five_small_three_supplier

end OMA.EvenFiveTighter
