import SK1271End
import SK1172Copy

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


open Finset Cone.Proof OAI.NumberTheory.ExtendedRiemannHypothesis
attribute [local instance] Cone.costs
set_option maxHeartbeats 3800000
set_option maxRecDepth 41000
variable {X : Type} [Finite X] [Nonempty X]
    (A : Env X) (V : View Plane X) (hV : V.Separates)
    {J : Type} [Fintype J] {Y : J → Type}
    (a : J → Plane) (z : ∀ j, X → Y j)

def include1272 (D : Finset J) := V ⊔ D.sup fun j => View.copy (a j) (z j)

omit [Nonempty X] in
include hV in
theorem simultaneous1272
    (h : ∀ j, ∀ (L : PriceModel) (q : Body L X),
      (Body.view L V + q + Body.tap L (a j) (z j)).cost A = (Body.view L V + q).cost A) :
    let W := include1272 V a z univ
    V ≤ W ∧ W.Separates ∧ (∀ j, W.Has (a j) (z j)) ∧
    ∀ (L : PriceModel) (q : Body L X),
      (Body.view L W + q).cost A = (Body.view L V + q).cost A := by
  intro W
  have he : V ≤ W := le_sup_left
  refine ⟨he,hV.mono he,fun j => View.copy_le_iff.mp
    (le_sup_of_le_right (Finset.le_sup (f:=fun j => View.copy (a j) (z j)) (mem_univ j))),?_⟩
  intro L q
  have hc (D : Finset J) :
      (Body.view L (include1272 V a z D) + q).cost A =
      (Body.view L V + q).cost A := by
    induction D using Finset.induction_on with
    | empty => simp [include1272]
    | @insert j D _ ih =>
      refine Eq.trans ?_ ih
      let B := D.sup fun j => View.copy (a j) (z j)
      have ht := h j L (Body.view L B + q)
      simp only [include1272,Finset.sup_insert,Body.view_sup]
      rw [show Body.view L V + (Body.view L (View.copy (a j) (z j)) + Body.view L B) + q =
          Body.view L V + (Body.view L B + q) + Body.tap L (a j) (z j)
        by unfold Body.tap; ac_rfl,ht,add_assoc]
  exact hc univ

include hV in
theorem place1272 {I : J → Sector} {b : J → Plane}
    (ht : ∀ j, V.Has (b j) (z j))
    (hx : ∀ j, A.Typed (I j) (z j))
    (ha : ∀ j, ∀ r ∈ I j, temp r (a j) ≤ temp r (b j)) :
    let W := include1272 V a z univ
    V ≤ W ∧ W.Separates ∧ (∀ j, W.Has (a j) (z j)) ∧
    ∀ (L : PriceModel) (q : Body L X),
      (Body.view L W + q).cost A = (Body.view L V + q).cost A := by
  refine simultaneous1272 A V hV a z (fun j L q =>
    lower1172 A (Body.view L V + q) ((Body.sep_view hV).add_right _)
      (hx j) ?_ (ha j))
  rw [add_right_comm,Body.tap,← Body.view_sup,sup_eq_left.mpr (ht j).copy_le]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.include1272
#print axioms Erdos366.Skeleton.Neutral.simultaneous1272
#print axioms Erdos366.Skeleton.Neutral.place1272
