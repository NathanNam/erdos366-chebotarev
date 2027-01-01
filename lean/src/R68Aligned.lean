import R68Align
import R68AlignCoeff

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

theorem align (n m M : ℕ) (s : ℤ) (hs : (M:ℤ) = (m:ℤ)+s)
    (j : ℕ) (a : Plane) (f : ℝ → ℝ) :
    literalJet Z I n M (monomial v.resPrime τ j) a f =
    literalJet Z I n m ((slotXi (prism v.resPrime) s τ)^j) a (fun r => f ((p:ℝ)^s*r)) := by
  unfold literalJet
  rw [rescale_master Z I E n m M s hs]
  apply congrArg (fun P : Probe Z.series I (fun i => Over E (T Z n i)) => P.pull a (overLit Z E n))
  apply coincident
  filter_upwards [aligned_rep Z E n m M s hs τ j] with i hi
  intro x
  rw [Coeff.act_apply,Coeff.act_apply,monomial,hi]

theorem alignment (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (a : ℝ) (s : ℤ) (hs : (M:ℤ) = (m:ℤ)+s)
    (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hj : j ≤ J)
    (hl : J+n-1 ≤ l) (hk : l < k) (hM : l < M)
    (hb : IsBand b) (hf : Window 0 f) (ht : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0)
    (he : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ min (n:ℝ) ((p:ℝ)^(k-l))*Real.log p)
    (he' : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ min (n:ℝ) ((p:ℝ)^(M-l))*Real.log p) :
    arithmetic Z I ι σ a j l k f =
      literalJet Z I l m ((slotXi (prism v.resPrime) s (branchOf (v := v) ι σ))^j)
        (up a) (fun r => f ((p:ℝ)^s*r)) := by
  rw [root_independence Z I ι σ a hκ hJ hn hj hl hk hM hb hf ht he he']
  exact align Z I _ l m M s hs j _ _

end
end Erdos366.Rho
