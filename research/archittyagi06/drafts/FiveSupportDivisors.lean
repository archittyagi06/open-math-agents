import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace FiveSupportDivisors

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod)

private theorem period {r t : ℕ} (hp : 2^t ≡ 1 [MOD r]) (d : ℕ) :
    2^d + 1 ≡ 2^(d%t) + 1 [MOD r] := by
  have htop : 2^(t*(d/t)) ≡ 1 [MOD r] := by
    rw [pow_mul]
    simpa only [one_pow] using hp.pow (d/t)
  have h := (Nat.ModEq.refl (2^(d%t))).mul htop
  rw [←pow_add,Nat.mod_add_div,mul_one] at h
  exact h.add (Nat.ModEq.refl 1)

private theorem residues : ∀ k : Fin 520, k.val%2=1 →
    (11 ∣ 2^k.val+1 ∨ 17 ∣ 2^k.val+1 ∨ 41 ∣ 2^k.val+1 ∨ 53 ∣ 2^k.val+1) →
    k.val%5=0 := by decide +kernel

/-- In both five-prime supports, the only possible residue-two seed primes
are 11, 17, 41 and 53. This purely arithmetic consequence uses that restriction alone. -/
theorem every_divisor_one_mod_three {a : ℕ} (ha : a%6=1)
    (allowed : ∀ r : ℕ, r.Prime → r%3=2 → r∣2^a+1 → r∈({11,17,41,53}:Finset ℕ)) :
    ∀ d : ℕ, d∣a → d%3=1 := by
  have oddA : Odd a := Nat.odd_iff.mpr (by omega)
  have lift {d : ℕ} (hd : d∣a) : 2^d+1∣2^a+1 := by
    obtain ⟨k,hk⟩ := hd
    have hkodd := (Nat.odd_mul.mp (hk ▸ oddA)).2
    rw [hk,pow_mul]
    simpa only [one_pow] using hkodd.nat_add_dvd_pow_add_pow (2^d) 1
  have force {d : ℕ} (hd : d∣a) (h3 : d%3=2) : 5∣d := by
    obtain ⟨k,hk⟩ := hd
    have ho := (Nat.odd_mul.mp (hk ▸ oddA)).1
    obtain ⟨q,hq,hmod⟩ := exists_quot_mod (z:=2) ho
    obtain ⟨r,hr,hrq,hr3⟩ := exists_prime_mod3 q (hmod.trans h3)
    have dr : r∣2^d+1 := by
      rw [add_comm (2^d) 1,hq]
      exact hrq.trans (dvd_mul_left ..)
    have mem := allowed r hr hr3 (dr.trans (lift ⟨k,hk⟩))
    have per : 2^520 ≡ 1 [MOD r] := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl|rfl|rfl|rfl <;> decide +kernel
    have dr' : r∣2^(d%520)+1 := Nat.dvd_of_mod_eq_zero
      ((period per d).symm.trans (Nat.mod_eq_zero_of_dvd dr))
    have oddmod := Nat.odd_iff.mp ho
    have rem := residues ⟨d%520,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at mem
      rcases mem with rfl|rfl|rfl|rfl <;> dsimp <;> tauto)
    dsimp at rem
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have no25 : ¬25∣a := by
    intro h
    have hh := allowed 251 (by decide) (by decide)
      ((by decide +kernel : 251∣2^25+1).trans (lift h))
    norm_num at hh
  have no5 : ¬5∣a := by
    rintro ⟨u,hu⟩
    have hu3 : u%3=2 := by omega
    have hua : u∣a := hu ▸ dvd_mul_left _ _
    obtain ⟨j,hj⟩ := force hua hu3
    exact no25 ⟨j,by omega⟩
  intro d hd
  have nz : d%3≠0 := fun h => by
    have h3 := (Nat.dvd_of_mod_eq_zero h).trans hd
    omega
  by_contra h
  exact no5 ((force hd (by omega)).trans hd)

end FiveSupportDivisors
