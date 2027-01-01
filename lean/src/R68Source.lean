import R68Aligned
import R68Joins

namespace Erdos366.Rho
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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
open Erdos366.Cyclic
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}

variable [IsGalois ℚ E]
variable (Z) (I : Sector) (τ : Fontaine.Branch v.resPrime E)

/-- Translate the floor and top together, keeping the height fixed. -/
theorem translated (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (a t : ℝ) (j L m : ℕ) (f : ℝ → ℝ) :
    arithmetic Z I ι σ (a+t) j L m f = (arithmetic Z I ι σ a j L m f).shift (up t) := by
  unfold arithmetic
  rw [base_shift,base_shift,Probe.shift_shift,up_add]

/-- Profile rules on the literal argument. The equality here is for p-simple bands. -/
theorem profile_laws (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (a : ℝ) (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hj : j ≤ J)
    (hl : J+n-1 ≤ l) (hm : l < m)
    (hb : IsBand b) (hf : Window 0 f) (hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0)
    (he : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ min (n:ℝ) ((p:ℝ)^(m-l))*Real.log p) :
    let H := arithmetic Z I ι σ a j l m f
    let C := BProbe.scale Z.U I (j * ∫ z in b, f z ∂logHaar)
    (H.cap (up a) ≤ C ∧ (SimpleBand p b → H.cap (up a) = C) ∧
      (j = 0 → H = Probe.tap (up a))) ∧
    H ≤ arithmetic Z I ι σ a J l m f ∧
    (∀ g, Window 0 g → (∀ᵐ z ∂logHaar, z ∉ b → g z = 0) →
      (∀ᵐ z ∂logHaar, z ∈ b → z * g z ≤ min (n:ℝ) ((p:ℝ)^(m-l))*Real.log p) →
      arithmetic Z I ι σ a j l m (f ⊔ g) = H ⊔ arithmetic Z I ι σ a j l m g) := by
  cases l with
  | zero => omega
  | succ l =>
    have h : j+n-1 ≤ l+1 := by omega
    exact ⟨literal_cap Z I _ _ hκ hm hn h hb hf hs he,
      literal_mono Z I _ _ hκ hm hn hj hb hf hs he,
      fun _ hg ht he' => literal_sup Z I _ _ hκ hm hn h hb hf hg hs ht he he'⟩

end
end Erdos366.Rho
