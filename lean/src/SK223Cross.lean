import SK221Frames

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


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep

/-- This vanishes precisely on the direction of the first row of a
nonsingular frame. -/
def cross223 (u v : E) : Row E →ₗ[E] E where
  toFun z := z 0 * v - z 1 * u
  map_add' z w := by simp only [Pi.add_apply]; ring
  map_smul' r z := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

omit [IsGalois ℚ E] [NumberField E] in
theorem crossValue223 (u v : E) (z : Row E) :
    cross223 u v z = z 0 * v - z 1 * u := rfl

omit [IsGalois ℚ E] [NumberField E] in
/-- The cross form recovers the negative of the second coefficient. -/
theorem crossCoeff223 (Q : Quad E) (a b : ℝ) (hd : Q.det = 1) (c : Fin 2 → E) :
    cross223 Q.a Q.b (∑ i, c i • (quadBox221 Q a b).b i) = -c 1 := by
  unfold Quad.det at hd
  rw [crossValue223]
  simp [quadBox221,Fin.sum_univ_two]
  linear_combination -(c 1) * hd

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cross223
#print axioms Erdos366.Skeleton.Neutral.crossValue223
#print axioms Erdos366.Skeleton.Neutral.crossCoeff223
