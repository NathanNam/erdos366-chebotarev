import R68Down
import Y69Source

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

def small (Z : ScaledModel v κ) (ρ : Down p n N d) (i : Z.ι) :=
  (ρ.r (Red p (Z.R i))).toAddMonoidHom

def big (Z : ScaledModel v κ) (ρ : Down p n N d) (i : Z.ι) :=
  (ρ.r (Z.R i)).toAddMonoidHom

theorem commute (Z : ScaledModel v κ) (ρ : Down p n N d) (i : Z.ι) :
    (small Z ρ i).comp (reduce Z N i) = (reduce Z n i).comp (big Z ρ i) := by
  ext x : 1
  exact (ρ.natural (Red.mk p) x).symm

theorem zoom_le (Z : ScaledModel v κ) (ρ : Down p n N d)
    (I : Sector) (h : Fits Z n (zoomed v.resPrime κ m f)) :
    (Z.win I (W.shape p n) 0 (zoomed v.resPrime κ m f)).pull 0 (big Z ρ) ≤
      Z.win I (W.shape p N) 0 (zoomed v.resPrime κ (m+d) f) := by
  have he := Z.win_pull_unary_le (I := I) h.win.toRadial ρ.op
    (by decide) (pow_pos v.resPrime.prop.pos _)
  rw [up_zero] at he
  refine he.trans_eq (congrArg (Z.win I (W.shape p N) 0) ?_)
  funext r
  simp only [zoomed,Nat.cast_one,div_one,Nat.cast_pow,pow_add]
  congr 1
  ring

theorem master_pull (Z : ScaledModel v κ) (ρ : Down p n N d)
    (I : Sector) (h : Fits Z n (zoomed v.resPrime κ m f))
    (h' : Fits Z N (zoomed v.resPrime κ (m+d) f)) :
    (master Z I h).pull (small Z ρ) ≤ master Z I h' := by
  apply (BProbe.pull_le_iff _ (Eventually.of_forall (onto Z N))).mp
  rw [BProbe.pull_pull,show (fun i => (small Z ρ i).comp (reduce Z N i)) =
    (fun i => (reduce Z n i).comp (big Z ρ i)) from funext (commute Z ρ),← BProbe.pull_pull]
  change (((master Z I h).pull (reduce Z n)).pull (big Z ρ)).raw ≤
    ((master Z I h').pull (reduce Z N)).raw
  rw [BProbe.raw_pull,recover,recover]
  exact zoom_le Z ρ I h

end
end Erdos366.Rho
