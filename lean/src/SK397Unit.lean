import SK393End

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


variable {K A : Type} [Field K] [CommRing A] (v : AbsoluteValue K ℝ) (φ : A →+* K)

theorem unit397 {r t : Aˣ} (hr : v (φ (r:A)) = 1) (ht : v (φ (t:A)) = 1) (a : A) :
    v (φ (normal381 r t a)) = v (φ a) := by
  have h := congrArg (fun x => v (φ x)) (cancel381 r t a)
  simpa only [map_mul,hr,ht,one_mul] using h

theorem front397 {r : Aˣ} (hr : v (φ (r:A)) = 1) (a : A) :
    v (φ (a * (r:A))) = v (φ a) := by
  rw [map_mul,map_mul,hr,mul_one]

theorem shift397 {D p q u w : K} (h : guard393 v D p q)
    (hu : v u = v p) (hw : v w = v q) : guard393 v D u w := by
  rw [guard393,hu,hw]
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.unit397
#print axioms Erdos366.Skeleton.Neutral.front397
#print axioms Erdos366.Skeleton.Neutral.shift397
