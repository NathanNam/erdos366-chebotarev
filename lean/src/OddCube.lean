import OddRotate
import OddExtract
import OddShared

namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

theorem cube_only {u m : ℕ} (hu : 1<u) (hsize : u<2^152)
    (he : u^2+u+1=m^3) : u=18 ∧ m=7 := by
  have hm : 1<m := by
    by_contra! h
    have z := Nat.pow_le_pow_left h 3
    rw [one_pow] at z
    omega
  have hsmall : m ≤ 2^102 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left hsize.le 2
    have h2 := Nat.pow_le_pow_left h.le 3
    omega
  obtain ⟨a,b,hf,heq⟩ := extract (by exact_mod_cast hu : 1<(u:ℤ))
    (by exact_mod_cast hm : 1<(m:ℤ)) (by exact_mod_cast he)
  have h : normE a b ≤ 2^102 := heq.trans_le (by exact_mod_cast hsmall)
  have h' := thue hf h
  have h7 : m=7 := by omega
  refine ⟨?_,h7⟩
  rw [h7] at he
  have h0 : (u:ℤ)^2+u+1=7^3 := by exact_mod_cast he
  have ht : ((u:ℤ)-18)*(u+19)=0 := by linarith only [h0]
  rcases mul_eq_zero.mp ht with ha|ha <;> omega

theorem no_cubic {n u : ℕ} (hn : 0<n) (hf : Nat.Full 2 n)
    (hu : n+1=u^3) (m : ℕ) : u^2+u+1≠m^3 ∧ u^2+u+1≠3*m^3 := by
  have hg : Nat.Full 3 (n+1) := hu.symm ▸ Paired366.power_full u 3
  have ub : n+1 < 2^456 := lt_of_le_of_lt (le_max_left _ _)
    (Consecutive366.uniform (Nat.succ_pos n) hn (.inl rfl) hg hf)
  have hb : u<2^152 := by
    rw [hu] at ub
    by_contra! large
    exact ub.not_ge ((by decide : (2:ℕ)^456 ≤ (2^152)^3).trans (Nat.pow_le_pow_left large 3))
  have h : 1<u := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    rw [one_pow] at this
    omega
  refine ⟨fun he => ?_,shared h⟩
  have hx := (cube_only h hb he).1
  rw [hx] at hu
  have z : n=5831 := by omega
  have hw := hf 17 (Nat.mem_primeFactors.mpr ⟨by decide,by rw [z];decide,hn.ne'⟩)
  rw [z] at hw
  exact (by decide : ¬ (17:ℕ)^2 ∣ 5831) hw

end Odd366
#print axioms Odd366.cube_only
#print axioms Odd366.no_cubic
