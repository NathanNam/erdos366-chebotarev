import T18Witt
import R18Signed

namespace Erdos366.Transport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep Erdos366.Layer Erdos366.Flag
open scoped TensorProduct
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {ι : Type} {m : ℕ}

theorem signed_step (s : ℤ) (x : (prism p).A) :
    signedFrob (prism p) (s-1) ((prism p).frob 1 x) = signedFrob (prism p) s x := by
  unfold signedFrob
  by_cases h : 0 < s
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), frob_add]
    congr 2
    omega
  rw [ite_eq_right (by omega)]
  apply ((prism p).frob (-(s-1)).toNat).injective
  rw [RingEquiv.apply_symm_apply]
  by_cases hn : s = 0
  · subst s
    rw [ite_eq_left le_rfl, show (0 : ℤ).toNat = 0 from rfl, frob_zero]
    rfl
  rw [ite_eq_right (by omega), show (-(s-1)).toNat = 1 + (-s).toNat by omega,
    ← frob_add, RingEquiv.apply_symm_apply]

def step (p : Nat.Primes) (E : Type) [Field E] : (prism p).R E ≃+* (prism p).R E :=
  slotTransport (prism p) E 1

omit [NumberField E] in
theorem step_tensor (a : (prism p).A) (t : 𝓞 E) :
    step p E (a ⊗ₜ[ℤ] t) = (prism p).frob 1 a ⊗ₜ[ℤ] t := by
  rw [step,slotTransport_tmul,signedFrob,ite_eq_left (by decide)]
  have he : ∀ y, ((prism p).frob 0).symm y = y := fun y =>
    ((prism p).frob 0).injective (by rw [RingEquiv.apply_symm_apply, frob_zero])
  rw [he]
  rfl

omit [NumberField E] in
theorem step_transport (s : ℤ) (z : (prism p).R E) :
    slotTransport (prism p) E (s-1) (step p E z) = slotTransport (prism p) E s z := by
  induction z using TensorProduct.inductionOn with
  | tmul a t => rw [step_tensor, slotTransport_tmul, signed_step, slotTransport_tmul]
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]

omit [NumberField E] in
theorem step_const (t : 𝓞 E) : step p E ((prism p).const E t) = (prism p).const E t := by
  change step p E ((1 : (prism p).A) ⊗ₜ[ℤ] t) = (1 : (prism p).A) ⊗ₜ[ℤ] t
  rw [step_tensor, map_one]

omit [NumberField E] in
theorem step_cutoff (u : Tilt p) :
    step p E (cutoff p ((prism p).R E) u) = cutoff p ((prism p).R E) (u ^ p.val) := by
  change step p E (bracket p u ⊗ₜ[ℤ] (1 : 𝓞 E)) = bracket p (u ^ p.val) ⊗ₜ[ℤ] (1 : 𝓞 E)
  rw [step_tensor,frob_bracket]

omit [NumberField E] in
theorem step_rep {x : E} {a : (prism p).R E} (ha : Represents p x a) : step p E a = a := by
  apply Layer.Represents.unique _ ha
  obtain ⟨n,z,hn,hz,he⟩ := ha
  exact ⟨n,z,hn,hz,by simpa only [map_mul, map_natCast, step_const] using congrArg (step p E) he⟩

end
end Erdos366.Transport
