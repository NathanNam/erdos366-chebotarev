import SK1103End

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


open Gauss Finset
variable {K B X ν : Type} [Field K] [Field B]
    (T R : Trial K ν X)
set_option maxHeartbeats 900000

def append1104 : Trial K ν X where
  env := T.env
  tap := T.tap
  S := T.S ⊕ R.S
  idx := Sum.elim T.idx R.idx
  finIdx s := by
    cases s with
    | inl i => exact T.finIdx i
    | inr i => exact R.finIdx i
  site := Sum.elim T.site R.site
  coeff s := match s with
    | .inl i => T.coeff i
    | .inr i => R.coeff i
  sep := T.sep
  unit s := by
    cases s with
    | inl i => exact T.unit i
    | inr i => exact R.unit i
  integral s := by
    cases s with
    | inl i => exact T.integral i
    | inr i => exact R.integral i

theorem appendDim1104 :
    (append1104 T R).dim = T.dim + ∑ i, Real.log (Nat.card (R.idx i)) := by
  rw [Trial.dim,Trial.dim,add_assoc]
  change Real.log (Nat.card X) + ∑ s : T.S ⊕ R.S, Real.log (Nat.card (Sum.elim T.idx R.idx s)) = _
  rw [Fintype.sum_sum_type]
  rfl

variable [Finite X] [Finite ν] (Q : Arena K B) (p : PriceAt B) (w : ν → ℝ)

theorem appendBody1104 : (append1104 T R).body Q p w =
    T.body Q p w + ∑ i, (R.leg Q p w i).atSite (R.site i) := by
  rw [Trial.body,Trial.body,add_assoc]
  change Body.view p.lab T.tap +
    (∑ i : T.S ⊕ R.S, ((append1104 T R).leg Q p w i).atSite ((append1104 T R).site i)) = _
  rw [Fintype.sum_sum_type]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.append1104
#print axioms Erdos366.Skeleton.Neutral.appendDim1104
#print axioms Erdos366.Skeleton.Neutral.appendBody1104
