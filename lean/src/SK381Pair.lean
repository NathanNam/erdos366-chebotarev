import SK381Step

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


variable {A : Type} [CommRing A]

def layer381 (n : ℕ) (D c C H B a b e f : A) (r s u v t : Aˣ) (z : Raw337 A) : Raw337 A :=
  step337 n D c C t (normal381 r t a) H (normal381 s t b) B
    (twist337 (normal381 r t (e*↑u)) (normal381 s t (f*↑v)) z)

theorem pair381 (n : ℕ) (D c C H B a b e f : A) (r s u v t : Aˣ) (z : Raw337 A) :
    let y := layer381 n D c C H B a b e f r s u v t z
    let w := (1-D)*normal381 r t (e*↑u)*normal381 s t (f*↑v)
    (w ∣ (r:A)*y.u - (a+e*(↑u*z.u))) ∧
      (w ∣ (s:A)*y.v - (b+f*(↑v*z.v))) := by
  let p := normal381 r t (e*↑u)
  let q := normal381 s t (f*↑v)
  refine ⟨coord381 n D c p q z.x a e z.u B r t u rfl,?_⟩
  have h := coord381 n D c q p z.x b f z.v H s t v rfl
  rw [mul_right_comm (1-D) q p, mul_comm q p] at h
  exact h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.layer381
#print axioms Erdos366.Skeleton.Neutral.pair381
