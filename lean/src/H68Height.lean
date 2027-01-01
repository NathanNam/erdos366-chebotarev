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
/-- Height left above a floor raised by s. -/
def lowered (s : ℝ) (f : ℝ → ℝ) (z : ℝ) := max 0 (f z - s)

theorem lower_win (hs : 0 ≤ s) (hf : Window 0 f) : Window 0 (lowered s f) :=
  (hf.shift (-s)).raise (by simpa)

theorem lower_le (hs : 0 ≤ s) (hf : Window 0 f) (z : ℝ) (hz : 0 < z) :
    lowered s f z ≤ f z := max_le (hf.le hz) (sub_le_self _ hs)

theorem lower_admissible (hs : 0 ≤ s) (hf : Admissible b X f) :
    Admissible b X (lowered s f) := by
  refine ⟨lower_win hs hf.1,?_,?_⟩
  · filter_upwards [hf.2.1] with z hz h
    simp [lowered,hz h,hs]
  · filter_upwards [logHaar_ae_pos,hf.2.2] with z hz he h
    exact (mul_le_mul_of_nonneg_left (lower_le hs hf.1 z hz) hz.le).trans (he h)

theorem lower_top (a t : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    t + lowered (t-a) f z = max t (a + f z) := by
  unfold lowered
  rw [add_max,add_zero]
  congr 1
  ring

end
end Erdos366.Raise
