import SK1170End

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
variable {X : Type} [Finite X] [Nonempty X] {L : PriceModel}
    (A : Env X) (c : Body L X)
set_option maxHeartbeats 900000
set_option maxRecDepth 26000

theorem lower1172 {Y : Type} {f : X → Y} {I : Sector} {a h : Plane}
    (hc : c.Sep) (hf : A.Typed I f) (ht : c + Body.tap L h f = c)
    (ha : ∀ r ∈ I, temp r a ≤ temp r h) :
    (c + Body.tap L a f).cost A = c.cost A := by
  have e := Costs.cost_taps_eq hc hf (Finset.singleton_nonempty h)
    (by rw [Body.taps_singleton,ht]) {a} (by simpa only [mem_singleton,forall_eq,topTemp_singleton] using ha)
  rwa [Body.taps_singleton] at e

theorem assemble1172 {J : Type} [Fintype J] {Y : J → Type} {Z : Type}
    {I : J → Sector} {h : J → Plane} {a : Plane}
    (x : ∀ j, X → Y j) (z : X → Z) (hc : c.Sep)
    (hx : ∀ j, A.Typed (I j) (x j))
    (ht : ∀ j, c + Body.tap L (h j) (x j) = c)
    (ha : ∀ j, ∀ r ∈ I j, temp r a ≤ temp r (h j)) (hz : ∀ u v, (∀ j, x j u = x j v) → z u = z v) :
    (c + Body.tap L a z).cost A = c.cost A := by
  let f := fun u j => x j u
  have he : Body.tap L a f = ∑ j, Body.tap L a (x j) := by
    simpa only [Body.taps_singleton] using
      (taps_split (L:=L) (S:={a}) (f:=f) x (fun _ _ => funext_iff))
  have hs (s : Finset J) : (c + ∑ j ∈ s, Body.tap L a (x j)).cost A = c.cost A := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,add_comm (Body.tap _ _ _),← add_assoc]
      exact (lower1172 A _ (hc.add_right _) (hx i)
        (by rw [add_right_comm,ht i]) (ha i)).trans ih
  refine le_antisymm ?_ (Costs.cost_mono A hc (hc.add_right _) (Body.le_add ..))
  have hh := Body.tap_mono L a (f:=z) (g:=f) (fun u v e => hz u v (congrFun e))
  rw [he] at hh
  exact (Costs.cost_mono A (hc.add_right _) (hc.add_right _) (add_le_add le_rfl hh)).trans_eq
    (hs univ)

/-- The separating view alone supplies a copy at any site cold enough
    on each coordinate's own sector, even in an arbitrary background. -/
theorem copy1172 {J : Type} [Fintype J] {Y : J → Type} {Z : Type}
    {I : J → Sector} {h : J → Plane} {a : Plane}
    (V : View Plane X) (hV : V.Separates) (q : Body L X)
    (x : ∀ j, X → Y j) (z : X → Z)
    (hx : ∀ j, A.Typed (I j) (x j))
    (ht : ∀ j, V.Has (h j) (x j))
    (ha : ∀ j, ∀ r ∈ I j, temp r a ≤ temp r (h j))
    (hz : ∀ u v, (∀ j, x j u = x j v) → z u = z v) :
    (Body.view L V + q + Body.tap L a z).cost A = (Body.view L V + q).cost A := by
  refine assemble1172 A _ x z ((Body.sep_view hV).add_right _) hx ?_ ha hz
  intro j
  rw [add_right_comm,Body.tap,← Body.view_sup,sup_eq_left.mpr (ht j).copy_le]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lower1172
#print axioms Erdos366.Skeleton.Neutral.assemble1172
#print axioms Erdos366.Skeleton.Neutral.copy1172
