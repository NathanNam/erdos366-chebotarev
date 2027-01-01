import C64Master
import C64Kernel

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val

variable {n : ℕ} {g : ℝ → ℝ}

theorem recover (I : Sector) (h : Fits Z n f) :
    ((master Z I h).pull (reduce Z n)).raw = Z.win I (W.shape p n) 0 f :=
  descend Z h I

theorem fit_mono (I : Sector) (h : Fits Z n f) (h' : Fits Z n g)
    (hle : ∀ r, 0 < r → f r ≤ g r) :
    master Z I h ≤ master Z I h' := by
  apply (BProbe.pull_le_iff _ (Eventually.of_forall (onto Z n))).mp
  change ((master Z I h).pull (reduce Z n)).raw ≤ ((master Z I h').pull (reduce Z n)).raw
  rw [recover,recover]
  exact Z.win_mono h.win.toRadial h'.win.toRadial hle

def bracket (n : ℕ) (z : ℂ_[p]) (j : Z.ι) : T Z n j :=
  W.teich (Red.mk p (Z.sec z j))

theorem pull_bracket (hκ : 0 < κ) (I : Sector) (h : Fits Z n f) (h' : Fits Z n g)
    {z : ℂ_[p]} (hz : ‖z‖ ≤ 1) (hne : z ≠ 0)
    (hg : ∀ r, 0 < r → g r = max 0 (f r - (κ * (-Real.log ‖z‖)) / r)) :
    (master Z I h).pull (mult (bracket Z n z)) = master Z I h' := by
  apply (BProbe.pull_inj _ (Eventually.of_forall (onto Z n))).mp
  rw [BProbe.pull_pull]
  have e := BProbe.pull_pull (master Z I h) (reduce Z n)
    (fun j => .mulLeft (W.teich (Z.sec z j)))
  refine ((BProbe.pull_congr _ ?_).trans e.symm).trans ?_
  · exact Eventually.of_forall fun j x => by simp [reduce,mult,bracket]
  apply BProbe.raw_injective
  rw [BProbe.raw_pull,recover,recover,← Z.view_full,← up_zero]
  refine (Z.view_pull_witt_sec h.win.toRadial hz hne).trans ?_
  rw [Z.view_full]
  exact Z.win_congr
    (h.win.toRadial.tilt (mul_nonneg hκ.le (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hz))))
    h'.win.toRadial (fun r hr => (hg r hr).symm)

end
end Erdos366.Columns
