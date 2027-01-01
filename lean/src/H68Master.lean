import T68Source

namespace Erdos366.Raise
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
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob Erdos366.Tile

variable {s : ℝ}
theorem cool_master (I : Sector) (hf : Fits Z n f) (hg : Fits Z n g)
    (hs : 0 ≤ s) (he : ∀ z, 0 < z → g z = max 0 (f z - s)) :
    (master Z I hf).cool s = master Z I hg := by
  apply (BProbe.pull_inj _ (Eventually.of_forall (onto Z n))).mp
  apply BProbe.raw_injective
  have ht : 0 + -s ≤ 0 := by simpa
  have h := hf.win.toRadial
  rw [← BProbe.cool_pull,BProbe.raw_cool _ hs,recover,recover,← up_neg,Z.win_shift h,
    ← up_zero,Z.win_raise (h.shift _) ht]
  exact Z.win_congr ((h.shift _).raise ht) hg.win.toRadial fun z hz => (he z hz).symm

end
end Erdos366.Raise
