import PairedBounds
import PairedShape

namespace Paired366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1300

variable {n t k : ℕ}

theorem power_full (t k : ℕ) : Nat.Full k (t^k) := by
  intro p hp
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
  exact pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow d) _

theorem root_bound {M : ℕ} (hk : 0 < k) (h : t^k < 2^(M+1)) :
    t < 2^((M+k)/k) := by
  have he : M+1 ≤ (M+k)/k*k := by
    have hl := Nat.mod_lt (M+k) hk
    have hd := Nat.mod_add_div (M+k) k
    rw [Nat.mul_comm ((M+k)/k)]
    omega
  by_contra! hh
  have h1 := Nat.pow_le_pow_left hh k
  rw [← pow_mul] at h1
  exact h.not_ge ((Nat.pow_le_pow_right (by decide : 0<2) he).trans h1)

theorem power_limits (hn : 0 < n) (hf : Nat.Full 2 n) (hk : 6 ≤ k)
    (ht : n+1 = t^k) :
    1 < t ∧ k ≤ 260 ∧ t < 2^((260+k)/k) := by
  have hl : 1 < t := by
    by_contra! h
    have he := Nat.pow_le_pow_left h k
    rw [one_pow] at he
    omega
  have hb := bound6 hf (ht.symm ▸ weaken (power_full t k) hk)
  rw [ht] at hb
  have hu : k < 261 := by
    by_contra! he
    exact hb.not_ge ((Nat.pow_le_pow_right (by decide : 0<2) he).trans (Nat.pow_le_pow_left hl k))
  exact ⟨hl,by omega,root_bound (M:=260) (by omega) hb⟩

theorem power_domain (hn : 0 < n) (hf : Nat.Full 2 n) (hk : 6 ≤ k)
    (ht : n+1 = t^k) :
    k ≤ 260 ∧ t < 2^((260+k)/k) ∧
    ∃ c x y : ℕ, c ∣ k ∧ 0<c ∧ 0<x ∧ 0<y ∧ t=c*x^2*y^3+1 := by
  obtain ⟨h,he,hu⟩ := power_limits hn hf hk ht
  have heq : t^k-1=n := by omega
  exact ⟨he,hu,factors (by omega) h (by rwa [heq])⟩

end
end Paired366
open Paired366
#print axioms Paired366.power_full
#print axioms Paired366.root_bound
#print axioms Paired366.power_limits
#print axioms Paired366.power_domain
