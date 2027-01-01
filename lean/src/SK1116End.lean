import SK1110End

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


open Gauss
set_option maxHeartbeats 1400000
set_option maxRecDepth 40000
variable {F ν J X : Type} [Field F] (T R : Trial F ν X)

def split1116 : (append1104 T R).gears.idx ≃ T.gears.idx × R.gears.idx where
  toFun k := (fun i => k (.inl i), fun i => k (.inr i))
  invFun k := fun s => match s with
    | .inl i => k.1 i
    | .inr i => k.2 i
  left_inv k := by
    funext s
    cases s <;> rfl
  right_inv k := rfl

theorem splitCoeff1116 (u : X) (k : (append1104 T R).gears.idx) :
    (append1104 T R).gears.coeff u k =
      T.gears.coeff u ((split1116 T R k).1) * R.gears.coeff u ((split1116 T R k).2) := by
  change (∏ s : T.S ⊕ R.S, (append1104 T R).coeff s (k s) u) = _
  rw [Fintype.prod_sum_type]
  rfl

theorem embedCoeff1116 (f : ν → J) (u : X) (k : (embed1105 T f).gears.idx) :
    (embed1105 T f).gears.coeff u k = MvPolynomial.rename f (T.gears.coeff u k) := by
  change _ = MvPolynomial.rename f (∏ s, T.coeff s (k s) u)
  rw [map_prod]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.split1116
#print axioms Erdos366.Skeleton.Neutral.splitCoeff1116
#print axioms Erdos366.Skeleton.Neutral.embedCoeff1116
