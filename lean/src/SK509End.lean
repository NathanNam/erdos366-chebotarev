import SK507End
import SK491End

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


open WindowPrice Finset
variable {w v u r : ℝ}

def goal509 (b : Prop) (w v r y : ℝ) := target286 b (w*r) (v*r) (w-w*r) (v-v*r) y

theorem scale509 (b : Prop) (hw : 0 < w) (hv : 0 < v) (hu : 0 < u)
    (hr : 0 < r) (hlt : r < 1) (y : ℝ) :
    goal509 b (w*u) (v*u) r y = u * goal509 b w v r y := by
  have hm : 0 < w-w*r := sub_pos.mpr (mul_lt_of_lt_one_right hw hlt)
  have hn : 0 < v-v*r := sub_pos.mpr (mul_lt_of_lt_one_right hv hlt)
  have h := hom286 b hu (mul_pos hw hr) (mul_pos hv hr) hm hn y
  have h' : terminal259 (u*(w*r)) (u*(v*r)) = u*terminal259 (w*r) (v*r) := by
    unfold terminal259
    ring
  rw [h',mul_add u (target286 ..)] at h
  unfold goal509
  rw [mul_comm w u,mul_comm v u,mul_assoc u w r,mul_assoc u v r,← mul_sub,← mul_sub]
  exact add_right_cancel h

variable {K X J : Type} [Field K] {A : Env X} {N : ℕ}
  (P : Mux K A J (Fin 2) N)

theorem sum509 (b : Prop) (hr : Sensor.ratio (P.base 1) = Sensor.ratio (P.base 0))
    (y α : ℝ) :
    let r := Sensor.ratio (P.base 0)
    chain507 P (fun _ => y) b α =
      (∑ j : Fin N, r^j.val) * goal509 b (P.weight 0) (P.weight 1) r y +
      terminal259 (P.weight 0*r^N) (P.weight 1*r^N) + (P.weight 0+P.weight 1)*Real.exp (-2*α)/2 := by
  intro r
  simp only [chain507,split484,fund484,hr,Fin.val_last,Fin.val_castSucc,Fin.val_succ]
  rw [Finset.sum_mul]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) (sum_congr rfl fun j _ => ?_) rfl) rfl
  simp only [pow_succ,← mul_assoc]
  exact scale509 b (P.weight_pos 0) (P.weight_pos 1) (pow_pos (Sensor.ratio_pos _) _)
    (Sensor.ratio_pos _) (Sensor.ratio_lt _) y

variable (R : Mux K A Unit (Fin 2) 1)

theorem diagonal509 (b : Prop) (hr : Sensor.ratio (R.base 1) = Sensor.ratio (R.base 0))
    (g : Factor) (n : ℕ) (y α : ℝ) :
    let r := Sensor.ratio (R.base 0)
    chain507 (diagonal491 R g n) (fun _ => y) b α = g.val *
      ((∑ j : Fin (n+1), r^j.val) * goal509 b (R.weight 0) (R.weight 1) r y +
      terminal259 (R.weight 0*r^(n+1)) (R.weight 1*r^(n+1)) +
      (R.weight 0+R.weight 1)*Real.exp (-2*α)/2) := by
  have hh : Sensor.ratio ((diagonal491 R g n).base 1) =
      Sensor.ratio ((diagonal491 R g n).base 0) := by rw [ratio491,ratio491,hr]
  dsimp only
  rw [sum509 _ b hh,ratio491,price491,price491,scale509 b (R.weight_pos 0)
    (R.weight_pos 1) g.property (Sensor.ratio_pos _) (Sensor.ratio_lt _)]
  unfold terminal259
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.goal509
#print axioms Erdos366.Skeleton.Neutral.scale509
#print axioms Erdos366.Skeleton.Neutral.sum509
#print axioms Erdos366.Skeleton.Neutral.diagonal509
