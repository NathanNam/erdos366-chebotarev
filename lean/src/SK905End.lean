import SK904End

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


open Finset WindowPrice Sensor
variable {D : Type} [Fintype D] (I : D → Band)
set_option maxHeartbeats 4700000
set_option maxRecDepth 24000

theorem scaleStep905 (x : D → ℕ) (i : D) (t : ℕ) :
    (scale901 I (x + axis904 i t)).val = (scale901 I x).val * (ratio (I i))^t := by
  simp only [scale901,Pi.add_apply,pow_add,prod_mul_distrib]
  have he : (∏ j, ratio (I j)^axis904 i t j) = ratio (I i)^t := by
    rw [prod_eq_single i]
    · simp [axis904]
    · intro j _ hj
      simp [axis904,hj]
    simp
  rw [he]

def slot905 (g : Factor) (x : D → ℕ) (i : D) : Band :=
  (I i).scale ((g * scale901 I x).val)⁻¹ (inv_pos.mpr (g * scale901 I x).property)

theorem start905 (g : Factor) (x : D → ℕ) (i : D) :
    (slot905 I g x i).lo = (I i).lo / (g.val * (scale901 I x).val) := by
  rw [div_eq_inv_mul]
  rfl

theorem end905 (g : Factor) (x : D → ℕ) (i : D) :
    (slot905 I g x i).hi = (I i).hi / (g.val * (scale901 I x).val) := by
  rw [div_eq_inv_mul]
  rfl

theorem continue905 (g : Factor) (x : D → ℕ) (i : D) (t : ℕ) :
    slot905 I g (x + axis904 i t) i = bandAt (slot905 I g x i) t := by
  ext
  · rw [bandAt_lo,start905,start905,scaleStep905]
    simp only [slot905,ratio_scale]
    rw [div_div, mul_assoc]
  · rw [bandAt_hi,end905,end905,scaleStep905]
    simp only [slot905,ratio_scale]
    rw [div_div, mul_assoc]

theorem join905 (g : Factor) (x : D → ℕ) (i : D) :
    (slot905 I g x i).hi = (slot905 I g (x + axis904 i 1) i).lo := by
  rw [continue905,bandAt_lo,pow_one,ratio]
  field_simp [(slot905 I g x i).pos,(slot905 I g x i).hi_pos]
  rw [mul_div_cancel_right₀ _ (slot905 I g x i).pos.ne']

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scaleStep905
#print axioms Erdos366.Skeleton.Neutral.slot905
#print axioms Erdos366.Skeleton.Neutral.start905
#print axioms Erdos366.Skeleton.Neutral.end905
#print axioms Erdos366.Skeleton.Neutral.continue905
#print axioms Erdos366.Skeleton.Neutral.join905
