import SK259Arithmetic

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Finset

def value386 (w : ℝ) :=
  ((1 - Real.eulerMascheroniConstant)*w + w*Real.log w)/2

theorem head386 (α : ℝ) {w : ℝ} (hw : 0 < w) :
    w/2 - w*(-Real.log (w*Real.exp (-2*α))/2) + w*PowerPrice.lossRate α =
      value386 w + w*Real.exp (-2*α)/2 := by
  rw [Real.log_mul hw.ne' (Real.exp_pos _).ne',Real.log_exp]
  unfold value386 PowerPrice.lossRate
  ring

theorem live386 (w q m A d y : ℝ) (hm : 0 < m) (ha : 0 < A) (hd : 0 < d)
    (hy : 0 < y) (he : m = w-q) :
    (m*Real.log A + q*Real.log d)/2 +
      m*Real.log (y/Real.sqrt (m*A)) - q*Real.log (Real.sqrt d) =
    rawOne (q,w)/2 + m*Real.log y + value386 q - value386 w := by
  rw [Real.log_div hy.ne' (Real.sqrt_pos.mpr (mul_pos hm ha)).ne',
    Real.log_sqrt (mul_pos hm ha).le, Real.log_sqrt hd.le, Real.log_mul hm.ne' ha.ne']
  unfold rawOne value386
  dsimp only
  rw [← he]
  rw [show w = m + q by linarith]
  ring

theorem tail386 {w : ℝ} (hw : 0 < w) :
    value386 w + w*Real.log (1/Real.sqrt w) =
      w*(1-Real.eulerMascheroniConstant)/2 := by
  rw [one_div,Real.log_inv,Real.log_sqrt hw.le]
  unfold value386
  ring

theorem telescope386 {N : ℕ} (w : Fin (N+1) → ℝ) :
    ∑ j : Fin N, (value386 (w j.succ) - value386 (w j.castSucc)) =
      value386 (w (Fin.last N)) - value386 (w 0) := by
  have h := (Fin.sum_univ_succ (fun j => value386 (w j))).symm.trans
    (Fin.sum_univ_castSucc (fun j => value386 (w j)))
  rw [sum_sub_distrib]
  linarith

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.value386
#print axioms Erdos366.Skeleton.Neutral.head386
#print axioms Erdos366.Skeleton.Neutral.live386
#print axioms Erdos366.Skeleton.Neutral.tail386
#print axioms Erdos366.Skeleton.Neutral.telescope386
