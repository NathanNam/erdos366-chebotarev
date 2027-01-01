import R68AlignCoeffBase
import A64Tensor

namespace Erdos366.Rho
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open Erdos366.Action Erdos366.Columns NumberField
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
local notation "p" => v.resPrime.val
open Global366.Jet.L63
open scoped TensorProduct

variable (E : Type) [Field E]

theorem wrap_tmul {A : Type} [CommRing A] (a : A) (t : 𝓞 E) :
    wrap E A (a ⊗ₜ[ℤ] t) = Over.l a * Over.r t := by
  rw [← wrap_left E A,← wrap_right E A,← map_mul]
  congr 1
  change a ⊗ₜ[ℤ] t = (a ⊗ₜ[ℤ] (1 : 𝓞 E)) * ((1 : A) ⊗ₜ[ℤ] t)
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

theorem transport_zero (q : Nat.Primes) (a : (prism q).R E) :
    slotTransport (prism q) E 0 a = a := by
  induction a using TensorProduct.inductionOn with
  | tmul a t =>
    rw [slotTransport_tmul]
    have h0 : signedFrob (prism q) 0 = (prism q).frob 0 := by simp [signedFrob]
    rw [h0,RingEquiv.symm_apply_apply]
  | add _ _ h₁ h₂ => rw [map_add,h₁,h₂]

variable [NumberField E]

theorem tensor_transport (n m m' : ℕ) (s : ℤ) (hs : (m':ℤ) = (m:ℤ) + s)
    (a : (prism v.resPrime).R E) :
    extend (ordinary Z n m') E (wrap E _ (slotTransport (prism v.resPrime) E s a)) =
      extend (ordinary Z n m) E (wrap E _ a) := by
  induction a using TensorProduct.inductionOn with
  | tmul a t =>
    rw [slotTransport_tmul,wrap_tmul,wrap_tmul,map_mul,map_mul,extend_left,extend_left,
      extend_right,extend_right,ordinary_transport Z n m m' s hs]
  | add _ _ h₁ h₂ => rw [map_add,map_add,map_add,map_add,map_add,h₁,h₂]

/-- Moving from m+s to m takes each tensor coefficient to its inverse
transport. This identity holds for every fixed coefficient on an
ultrafilter-large set. -/
theorem aligned_coeff (n m m' : ℕ) (s : ℤ) (hs : (m':ℤ) = (m:ℤ) + s)
    (a : (prism v.resPrime).R E) :
    ∀ᶠ i in Z.U, (action Z E n m').rep a i =
      (action Z E n m).rep ((slotTransport (prism v.resPrime) E s).symm a) i := by
  apply GermRing.eq.mp
  unfold action
  rw [represents,represents]
  have h := tensor_transport Z E n m m' s hs ((slotTransport (prism v.resPrime) E s).symm a)
  rw [RingEquiv.apply_symm_apply] at h
  exact h

variable [IsGalois ℚ E]

/-- Spectral.tex 7203–7209. The chosen generators agree exactly under
the frame shift, including every nonnegative power. -/
theorem aligned_rep (n m m' : ℕ) (s : ℤ) (hs : (m':ℤ) = (m:ℤ) + s)
    (g : Fontaine.Branch v.resPrime E) (j : ℕ) :
    ∀ᶠ i in Z.U, (action Z E n m').rep ((slotXi (prism v.resPrime) 0 g)^j) i =
      (action Z E n m).rep ((slotXi (prism v.resPrime) s g)^j) i := by
  have h := aligned_coeff Z E n m m' s hs ((slotXi (prism v.resPrime) 0 g)^j)
  have hx : slotXi (prism v.resPrime) 0 g = zeroXi (prism v.resPrime) g := by
    rw [slotXi,← transport_zero E v.resPrime (zeroXi (prism v.resPrime) g),
      RingEquiv.symm_apply_apply,transport_zero]
  rw [map_pow,hx] at h
  rw [hx]
  exact h

end
end Erdos366.Rho
