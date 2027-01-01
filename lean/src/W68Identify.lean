import W68Back
import W68Forward

namespace Erdos366.First
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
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
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob Erdos366.Tile
open Erdos366.Raise
open scoped Topology
variable {D : Type} [Finite D] [Nonempty D]

variable [IsGalois ℚ E] (Z) (I : Sector) (ι : E →+* ℂ_[v.resPrime])
    (σ : E ≃ₐ[ℚ] E) (a : ℝ)
variable (φ : ∀ i, ModO E (v.resPrime.val^L) →+ Out Z L i)

/-- Equality on the actual literal ring, with arbitrary floor. -/
theorem identify (hφ : Label Z (branchOf (v := v) ι σ) L φ)
    (hκ : 0 < κ) (hn : 1 ≤ n) (hl : n ≤ L) (hm : L < m)
    (hb : IsBand b) (hf : Admissible b (top v.resPrime n L m) f) :
    arithmetic Z I ι σ a 1 L m f = (firstWin Z I L f φ).shift (up a) := by
  have h : ∀ g, Admissible b (top v.resPrime n L m) g →
      firstWin Z I L g φ ≤ arithmetic Z I ι σ 0 1 L m g :=
    fun _ hg => forward hφ (by omega : L ≤ m+1) I ι σ rfl hκ hg.1
  have he := le_antisymm (backward Z I ι σ φ (label_nat hφ) hκ hn hl hm hb hf h) (h f hf)
  rw [← he,arithmetic,arithmetic,base_shift,base_shift,up_zero,Probe.shift_zero]

end
end Erdos366.First
