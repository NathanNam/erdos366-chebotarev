import L63SlotShift
import L63SlotZero

/-! Slot evaluations on W(V₀) ⊗[ℤ] 𝓞 K with arbitrary signed shift.
Transport the principal kernel at shift zero along a tensor automorphism. -/
namespace Global366.Jet.L63
open OAI.NumberTheory.Beal.Jets NumberField
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {p : Nat.Primes} (F : Fontaine p) {K : Type} [Field K]

def slotEv (s : ℤ) (g : Fontaine.Branch p K) : F.R K →+* ℂ_[p] :=
  F.pair (F.θ.comp (signedFrob F s).toRingHom) (Fontaine.restriction g)

theorem slotEv_tmul (s : ℤ) (g : Fontaine.Branch p K) (a : F.A) (t : 𝓞 K) :
    slotEv F s g (a ⊗ₜ[ℤ] t) = F.θ (signedFrob F s a) * g t := rfl

theorem slotEv_incl (s : ℤ) (g : Fontaine.Branch p K) (a : F.A) :
    slotEv F s g (algebraMap F.A (F.R K) a) = F.θ (signedFrob F s a) :=
  F.pair_incl ..

def slotTransport (K : Type) [Field K] (s : ℤ) : F.R K ≃+* F.R K :=
  (Algebra.TensorProduct.congr
    ((signedFrob F s).trans (F.frob 0).symm).toIntAlgEquiv
    (AlgEquiv.refl (R := ℤ) (A₁ := 𝓞 K))).toRingEquiv

theorem slotTransport_tmul (s : ℤ) (a : F.A) (t : 𝓞 K) :
    slotTransport F K s (a ⊗ₜ[ℤ] t) = (F.frob 0).symm (signedFrob F s a) ⊗ₜ[ℤ] t := rfl

theorem slotEv_transport (s : ℤ) (g : Fontaine.Branch p K) (a : F.R K) :
    slotEv F s g a = F.ev 0 g (slotTransport F K s a) := by
  induction a using TensorProduct.inductionOn with
  | tmul a t =>
    rw [slotEv_tmul, slotTransport_tmul]
    change _ = F.θ (F.frob 0 ((F.frob 0).symm (signedFrob F s a))) * g t
    rw [RingEquiv.apply_symm_apply]
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]

variable [NumberField K]

theorem slotEv_norm (s : ℤ) (g : Fontaine.Branch p K) (a : F.R K) :
    ‖slotEv F s g a‖ ≤ 1 := by
  rw [slotEv_transport]
  exact F.norm_ev_le ..

variable (K) in
theorem slot_free : Module.Free F.A (F.R K) := Module.Free.of_basis (F.basis K)

variable (K) in
theorem slot_finite : Module.Finite F.A (F.R K) := Module.Finite.of_basis (F.basis K)

variable [IsGalois ℚ K]

def slotXi (s : ℤ) (g : Fontaine.Branch p K) : F.R K :=
  (slotTransport F K s).symm (zeroXi F g)

theorem slotEv_zero (s : ℤ) (g : Fontaine.Branch p K) (a : F.R K) :
    slotEv F s g a = 0 ↔ slotXi F s g ∣ a := by
  rw [slotEv_transport, zeroXi_ker,slotXi]
  constructor
  · intro h
    simpa only [RingEquiv.symm_apply_apply] using map_dvd (slotTransport F K s).symm h
  · intro h
    simpa only [RingEquiv.apply_symm_apply] using map_dvd (slotTransport F K s) h

theorem slotXi_regular (s : ℤ) (g : Fontaine.Branch p K) :
    slotXi F s g ∈ nonZeroDivisors (F.R K) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  apply (slotTransport F K s).injective
  rw [map_zero]
  apply (mem_nonZeroDivisors_iff_right.mp (zeroXi_regular F g))
  simpa only [slotXi,map_mul,map_zero,RingEquiv.apply_symm_apply] using
    congrArg (slotTransport F K s) hx

end
end Global366.Jet.L63
