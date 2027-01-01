import SK387End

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
variable {w v r y : ℝ}

def chain390 (w v r y α : ℝ) (m : ℕ) : ℝ :=
  let D := fun i : Fin (m+1) => w * r ^ i.val
  let E := fun i : Fin (m+1) => v * r ^ i.val
  sideTotal387 D (fun _ => y) α + sideTotal387 E (fun _ => y) α +
    ∑ i : Fin m, extra387 (D i.castSucc) (E i.castSucc) (D i.succ) (E i.succ) y

def goal390 (w v r y : ℝ) := target259 (w*r) (v*r) (w-w*r) (v-v*r) y

theorem term390 (hw : 0 < w) (hv : 0 < v) (hr : 0 < r) (hlt : r < 1) (y : ℝ) (j : ℕ) :
    target259 (w*r^(j+1)) (v*r^(j+1)) (w*r^j-w*r^(j+1)) (v*r^j-v*r^(j+1)) y =
      r^j * goal390 w v r y := by
  have hm : 0 < w-w*r := sub_pos.mpr (mul_lt_of_lt_one_right hw hlt)
  have hn : 0 < v-v*r := sub_pos.mpr (mul_lt_of_lt_one_right hv hlt)
  have h := hom260 (pow_pos hr j) (mul_pos hw hr) (mul_pos hv hr) hm hn y
  have hh : terminal259 (r^j*(w*r)) (r^j*(v*r)) = r^j*terminal259 (w*r) (v*r) := by
    unfold terminal259
    ring
  rw [hh, mul_add (r^j) (target259 ..)] at h
  rw [show w*r^(j+1) = r^j*(w*r) by ring,
    show v*r^(j+1) = r^j*(v*r) by ring,
    show w*r^j-r^j*(w*r) = r^j*(w-w*r) by ring,
    show v*r^j-r^j*(v*r) = r^j*(v-v*r) by ring]
  exact add_right_cancel h

theorem sum390 (hw : 0 < w) (hv : 0 < v) (hr : 0 < r) (hlt : r < 1)
    (hy : 0 < y) (α : ℝ) (m : ℕ) :
    chain390 w v r y α m = (∑ j : Fin m, r^j.val) * goal390 w v r y +
      terminal259 (w*r^m) (v*r^m) + (w+v)*Real.exp (-2*α)/2 := by
  let D := fun i : Fin (m+1) => w * r ^ i.val
  let E := fun i : Fin (m+1) => v * r ^ i.val
  have hh := joint387 D E (fun _ => y) (fun _ => hy) α
  refine hh.trans ?_
  have hD : D 0 = w := by simp [D]
  have hE : E 0 = v := by simp [E]
  rw [hD,hE,Finset.sum_mul]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ rfl) rfl
  exact Finset.sum_congr rfl (fun i _ => term390 hw hv hr hlt y i.val)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.chain390
#print axioms Erdos366.Skeleton.Neutral.goal390
#print axioms Erdos366.Skeleton.Neutral.term390
#print axioms Erdos366.Skeleton.Neutral.sum390
