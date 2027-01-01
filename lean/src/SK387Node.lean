import SK260Hom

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
variable {N : ℕ}

def side387 (w q y : ℝ) := rawOne (q,w)/2 + (w-q)*Real.log y
def extra387 (w v q t y : ℝ) :=
  ((w-q)+(v-t))/2 * Real.log (1+jointConstant/y) -
    rawBetween (q,w) (-v,-t)/2

theorem node387 (w v q t y : ℝ) (hy : 0 < y) :
    side387 w q y + side387 v t y + extra387 w v q t y =
      target259 q t (w-q) (v-t) y := by
  have hc : 0 < jointConstant := lt_trans (by norm_num) constantLower241
  have hlog : Real.log (y^2+jointConstant*y) = 2*Real.log y + Real.log (1+jointConstant/y) := by
    rw [show y^2+jointConstant*y = y^2*(1+jointConstant/y) by field_simp,
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat]
  unfold side387 extra387 target259
  rw [hlog,add_sub_cancel,add_sub_cancel]
  ring

def sideTotal387 (w : Fin (N+1) → ℝ) (y : Fin N → ℝ) (α : ℝ) :=
  (∑ j : Fin N, side387 (w j.castSucc) (w j.succ) (y j)) +
    w 0*Real.exp (-2*α)/2 + w (Fin.last N)*(1-Real.eulerMascheroniConstant)/2

theorem joint387 (w v : Fin (N+1) → ℝ) (y : Fin N → ℝ) (hy : ∀ i, 0 < y i) (α : ℝ) :
    sideTotal387 w y α + sideTotal387 v y α +
      (∑ i : Fin N, extra387 (w i.castSucc) (v i.castSucc) (w i.succ) (v i.succ) (y i)) =
    (∑ i : Fin N, target259 (w i.succ) (v i.succ)
      (w i.castSucc - w i.succ) (v i.castSucc - v i.succ) (y i)) +
      terminal259 (w (Fin.last N)) (v (Fin.last N)) +
      (w 0+v 0)*Real.exp (-2*α)/2 := by
  have h := Finset.sum_congr (s₁:=univ) rfl (fun i _ =>
    node387 (w i.castSucc) (v i.castSucc) (w i.succ) (v i.succ) (y i) (hy i))
  rw [sum_add_distrib,sum_add_distrib] at h
  unfold sideTotal387 terminal259
  rw [← h]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.side387
#print axioms Erdos366.Skeleton.Neutral.extra387
#print axioms Erdos366.Skeleton.Neutral.node387
#print axioms Erdos366.Skeleton.Neutral.sideTotal387
#print axioms Erdos366.Skeleton.Neutral.joint387
