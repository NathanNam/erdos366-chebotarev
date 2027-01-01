import U68Energy

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Jets NumberField
open scoped TensorProduct
variable {p : Nat.Primes} {F : Fontaine p} {E : Type} [Field E] [NumberField E]
variable {s t : ℤ} {d : ℕ}

theorem signed_power {a : F.A} (ha : a ∈ F.T) {n m : ℕ}
    (hm : (m:ℤ) = s+n) :
    (signedFrob F s a)^(p.val^n) = a^(p.val^m) := by
  unfold signedFrob
  split
  next h =>
    rw [F.frob_teich _ ha,← pow_mul,← pow_add,show s.toNat+n = m by omega]
  next h =>
    have h₁ := F.frob_teich (-s).toNat (F.frob_mem (-s).toNat ha)
    rw [RingEquiv.apply_symm_apply] at h₁
    rw [show n = (-s).toNat + m by omega,pow_add,pow_mul,← h₁]

theorem relative_power {a : F.A} (ha : a ∈ F.T) (ht : t = s+d) :
    signedFrob F t a = (signedFrob F s a)^(p.val^d) := by
  let n := (-s).toNat
  let m := s.toNat
  have h : (m:ℤ) = s+n := by unfold m n; omega
  apply (F.frob n).injective
  rw [F.frob_teich _ (signed_mem F t ha),map_pow,F.frob_teich _ (signed_mem F s ha),
    signed_power ha h,signed_power ha (show ((m+d:ℕ):ℤ) = t+n by omega),pow_add,pow_mul]

theorem evaluation_power {a : F.A} (ha : a ∈ F.T) (ht : t = s+d) :
    evalA F t a = (evalA F s a)^(p.val^d) := by
  change F.θ (signedFrob F t a) = F.θ (signedFrob F s a) ^ _
  rw [relative_power ha ht,map_pow]

end
end Erdos366.Sep
