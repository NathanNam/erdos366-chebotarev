import SK1094End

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


open Finset Cone.Proof
attribute [local instance] Cone.costs
variable {X : Type} [Finite X] [Nonempty X] {L : PriceModel}
    (A : Env X) (c : Body L X)
set_option maxHeartbeats 900000
set_option maxRecDepth 26000

variable {J Y Z B : Type} [Fintype J] (I : Sector) (x : J → X → Y) (w : J → X → Z)
    {a : ℝ} (h g : J → ℝ)

theorem double1096 (z : X → B) (hc : c.Sep)
    (hx : ∀ k, A.Typed I (x k)) (hw : ∀ k, A.Typed I (w k))
    (tx : ∀ k, c + Body.tap L (up (h k)) (x k) = c)
    (tw : ∀ k, c + Body.tap L (up (g k)) (w k) = c)
    (ax : ∀ k, a ≤ h k) (aw : ∀ k, a ≤ g k)
    (hz : ∀ u v, (∀ k, x k u = x k v) → (∀ k, w k u = w k v) → z u = z v)
    (q : Body L X) :
    (c + q + Body.tap L (up a) z).cost A = (c + q).cost A := by
  let T : J ⊕ J → Type := Sum.elim (fun _ => Y) (fun _ => Z)
  let b : ∀ j, X → T j := fun j => match j with
    | .inl k => x k
    | .inr k => w k
  refine assemble1092 A _ (I:=fun _ => I) (h:=Sum.elim h g)
    b z (hc.add_right _) ?_ ?_ ?_ ?_
  · rintro (k|k)
    · exact hx k
    · exact hw k
  · rintro (k|k)
    · rw [add_right_comm]; exact congrArg (· + q) (tx k)
    · rw [add_right_comm]; exact congrArg (· + q) (tw k)
  · rintro (k|k)
    · exact ax k
    · exact aw k
  · intro u v he
    exact hz u v (fun k => he (.inl k)) (fun k => he (.inr k))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.double1096
