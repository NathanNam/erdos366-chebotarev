import R68Move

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

/-- The arithmetic jet on the literal input at common floor a.
Only the input is restricted. The correction is made inside the full frame. -/
def arithmetic (Z : ScaledModel v κ) (I : Sector) (ι : E →+* ℂ_[v.resPrime])
    (σ : E ≃ₐ[ℚ] E) (a : ℝ) (j L m : ℕ) (f : ℝ → ℝ) :=
  literalJet Z I L m (monomial v.resPrime (branchOf (v := v) ι σ) j) (up a) f

/-- The compatibility assertions of Spectral 6.8, lines 6780–6790.
The two frame indices are arbitrary subject only to the original bounds. -/
theorem compatibility (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (a : ℝ) (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hj : j ≤ J)
    (hl : J+n-1 ≤ l) (hL : l ≤ L) (hm : l < m) (hM : L < M)
    (hb : IsBand b) (hf : Window 0 f) (hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0)
    (he : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ min (n:ℝ) ((p:ℝ)^(m-l))*Real.log p)
    (he' : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ min (n:ℝ) ((p:ℝ)^(M-L))*Real.log p) :
    (arithmetic Z I ι σ a j l m f).pull (up a) (red Z E hL) =
      arithmetic Z I ι σ a j L M f := by
  cases l with
  | zero => omega
  | succ l =>
    cases L with
    | zero => omega
    | succ L =>
      exact compatible Z I _ _ hκ hm hM hL hn (show j+n-1 ≤ l+1 by omega) hb hf hs he he'

theorem root_independence (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (a : ℝ) (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hj : j ≤ J)
    (hl : J+n-1 ≤ l) (hm : l < m) (hM : l < M)
    (hb : IsBand b) (hf : Window 0 f) (hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0)
    (he : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ min (n:ℝ) ((p:ℝ)^(m-l))*Real.log p)
    (he' : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ min (n:ℝ) ((p:ℝ)^(M-l))*Real.log p) :
    arithmetic Z I ι σ a j l m f = arithmetic Z I ι σ a j l M f := by
  have h := compatibility Z I ι σ a hκ hJ hn hj hl (le_refl _) hm hM hb hf hs he he'
  unfold arithmetic at *
  rwa [id_pull] at h

end
end Erdos366.Rho
