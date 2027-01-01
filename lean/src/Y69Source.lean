import Y69Frame
import Y69Window

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
variable {E : Type} [Field E] [NumberField E] {n l m j k : ℕ} {b : Set ℝ}
variable {Z} (B : Frame Z (l+1) m b)
variable {s t : ℤ} {g h : Fontaine.Branch v.resPrime E}
variable {u d : Tilt v.resPrime}

variable {α β : (prism v.resPrime).R E} {rate X : ℝ}

variable [IsGalois ℚ E]

/-- Spectral 6.9. A value-group ceiling X is represented by u. The master
uses the actual height profile and the correction uses a free tapped witness.
The single coefficient works at every floor on every admissible band. -/
theorem lemma_6_9 (Z : ScaledModel v κ) (hκ : 0 < κ)
    (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E) (s : ℤ)
    (_hj : 1 ≤ j) (_hn : 1 ≤ n)
    (hu : u ≠ 0) (hx : 0 < nu v.resPrime u)
    (he : (p:ℝ)^s * nu v.resPrime u ≤ (n:ℝ) * Real.log p)
    (hm : l+1 < m) (hl : j+n-1 ≤ l+1)
    (hc : nu v.resPrime u ≤ (p:ℝ)^(m-(l+1)) * Real.log p) :
    ∃ η : (prism v.resPrime).R E, ∀ (I : Sector) (a : ℝ) (b : Set ℝ), IsBand b →
      ∀ f, Window 0 f → (∀ᵐ r ∂logHaar, r ∉ b → f r = 0) →
      (∀ᵐ r ∂logHaar, r ∈ b → r * f r ≤ nu v.resPrime u) →
      let M := (unshifted Z E (l+1) m I f).shift (up a)
      let C := action Z E (l+1) m
      let ξ := slotXi (prism v.resPrime) s (branchOf (v := v) ι σ)
      let G := M.transfer (C.act (ξ^j)) (Probe.tap (up a))
      G = M.pull (up a) (C.act η) ∧
      G.cap (up a) = BProbe.scale Z.U I (j * ∫ r in b, f r ∂logHaar) := by
  obtain ⟨η,hη⟩ := uniform Z hκ s (branchOf (v := v) ι σ) hu hx he hm hl hc
  exact ⟨η,fun I a b => hη I (up a) b⟩

end
end Erdos366.Cyclic
