import SK384Edge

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


open PowerPrice Sensor
variable {K X J I : Type} [Field K] {A : Env X} {N : ℕ}
  (P : WindowPrice.Mux K A J I N)
set_option maxHeartbeats 3600000

def loss395 (T : ℝ) (i : I) (j : Fin (N+1)) :=
  P.score 1 T 0 0 i (j,none) -
    Fin.cases (motive:=fun _ => ℝ) 0 (fun k => P.score 1 T 0 0 i (k.castSucc,none)) j

theorem diff395 (T : ℝ) (i : I) (k : Fin N) :
    loss395 P T i k.succ = (bandAt (P.base i) k.succ.val).lo * T := by
  have hr := ratio_pos (P.base i)
  have hs := sub_pos.mpr (ratio_lt (P.base i))
  rw [loss395,Fin.cases_succ]
  simp only [WindowPrice.Mux.score, WindowPrice.Mux.coeffScore,Pi.zero_apply,
    add_zero,ite_self,sub_zero,one_mul,Fin.val_castSucc,Fin.val_succ,bandAt_lo,pow_succ]
  field_simp
  ring

theorem high395 (i : I) (j : Fin (N+1)) :
    Tendsto (fun T => loss395 P T i j) atTop atTop := by
  induction j using Fin.cases with
  | zero =>
    refine tendsto_atTop_mono' atTop ?_ (P.tendsto_coeffScore (N:=N) zero_lt_one i 0)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    have h := P.floorScore_pos zero_lt_one hT i
    simp only [loss395,Fin.cases_zero,WindowPrice.Mux.score,Pi.zero_apply,ite_self,
      sub_zero,add_zero]
    linarith
  | succ j =>
    simp only [diff395]
    exact tendsto_id.const_mul_atTop (bandAt _ _).pos

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.loss395
#print axioms Erdos366.Skeleton.Neutral.diff395
#print axioms Erdos366.Skeleton.Neutral.high395
