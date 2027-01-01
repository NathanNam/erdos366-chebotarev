import SK1091End
import OAI.NumberTheory.Beal.Cone.Hold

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

theorem lower1092 {Y : Type} {f : X → Y} {I : Sector} {a h : ℝ}
    (hc : c.Sep) (hf : A.Typed I f) (ht : c + Body.tap L (up h) f = c)
    (ha : a ≤ h) :
    (c + Body.tap L (up a) f).cost A = c.cost A := by
  have e := Costs.cost_taps_eq hc hf (Finset.singleton_nonempty (up h))
    (by rw [Body.taps_singleton,ht]) {up a} (by simpa using (show ∀ r ∈ I, a ≤ h from fun _ _ => ha))
  rwa [Body.taps_singleton] at e

theorem assemble1092 {J : Type} [Fintype J] {Y : J → Type} {Z : Type}
    {I : J → Sector} {h : J → ℝ} {a : ℝ}
    (x : ∀ j, X → Y j) (z : X → Z) (hc : c.Sep)
    (hx : ∀ j, A.Typed (I j) (x j))
    (ht : ∀ j, c + Body.tap L (up (h j)) (x j) = c)
    (ha : ∀ j, a ≤ h j) (hz : ∀ u v, (∀ j, x j u = x j v) → z u = z v) :
    (c + Body.tap L (up a) z).cost A = c.cost A := by
  let f := fun u j => x j u
  have he : Body.tap L (up a) f = ∑ j, Body.tap L (up a) (x j) := by
    simpa only [Body.taps_singleton] using
      (taps_split (L:=L) (S:={up a}) (f:=f) x (fun _ _ => funext_iff))
  have hs (s : Finset J) : (c + ∑ j ∈ s, Body.tap L (up a) (x j)).cost A = c.cost A := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi,add_comm (Body.tap _ _ _),← add_assoc]
      exact (lower1092 A _ (hc.add_right _) (hx i)
        (by rw [add_right_comm,ht i]) (ha i)).trans ih
  refine le_antisymm ?_ (Costs.cost_mono A hc (hc.add_right _) (Body.le_add ..))
  have hh := Body.tap_mono L (up a) (f:=z) (g:=f) (fun u v e => hz u v (congrFun e))
  rw [he] at hh
  exact (Costs.cost_mono A (hc.add_right _) (hc.add_right _) (add_le_add le_rfl hh)).trans_eq
    (hs univ)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lower1092
#print axioms Erdos366.Skeleton.Neutral.assemble1092
