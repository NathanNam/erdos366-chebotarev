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


open Gauss Degree PowerPrice Finset Asymptotic Real
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Degree.penaltyTheory
set_option maxHeartbeats 5000000
set_option maxRecDepth 64000

variable {X : Type} [Finite X] [Nonempty X] {L : PriceModel} (A : Env X) (c : Body L X)

theorem push1172 (hs : c.Sep) (p r : Plane) (z : X → L.K)
    (hf : ∀ q : Body L X, (c + q + Body.tap _ (r - p) z).cost A = (c + q).cost A)
    (q : Body L X) :
    (c.shift p + q + Body.tap _ r z).cost A = (c.shift p + q).cost A := by
  have ht := hs.add_right (q.shift (-p))
  have e := Costs.cost_shift A (ht.add_right (Body.tap _ (r - p) z)) p
  rw [hf, ← Costs.cost_shift A ht] at e
  simpa only [Body.add_shift,Body.shift_tap,Body.shift_shift,neg_add_cancel,
    Body.shift_zero,sub_add_cancel] using e

theorem drift1172 (hs : c.Sep) (p : Plane) (a b : Leg L X) (r : Plane) :
    (c.shift p + a.atSite r).cost A - (c.shift p + b.atSite r).cost A =
      (c + a.atSite (r-p)).cost A - (c + b.atSite (r-p)).cost A := by
  have e (d : Leg L X) : (c.shift p + d.atSite r).cost A =
      (c + d.atSite (r-p)).cost A + A.drift p := by
    simpa only [Body.add_shift,Leg.shift_atSite,sub_add_cancel] using
      (Costs.cost_shift A (hs.add_right (d.atSite (r-p))) p)
  rw [e,e,add_sub_add_right_eq_sub]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.push1172
#print axioms Erdos366.Skeleton.Neutral.drift1172
