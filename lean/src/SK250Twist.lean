import SK226End
import H57Deform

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


variable {S ν F : Type} [Field F] (Z : Matrix S S (MvPolynomial ν F))

/-- A matrix perturbation in the extra variable that vanishes under
formal specialization to one, retaining all original variables. -/
def twist250 : Matrix S S (MvPolynomial (Option ν) F) :=
  Matrix.of fun i j => (1 - MvPolynomial.X none) * MvPolynomial.rename some (Z i j)

theorem twistOne250 (i j : S) :
    Erdos366.Hermite.atOne (twist250 Z i j) = 0 := by
  have h : Erdos366.Hermite.atOne
      (MvPolynomial.X none : MvPolynomial (Option ν) F) = 1 := by
    change Polynomial.eval 1 (MvPolynomial.optionEquivLeft F ν (MvPolynomial.X none)) = _
    rw [MvPolynomial.optionEquivLeft_X_none,Polynomial.eval_X]
  rw [twist250,Matrix.of_apply,map_mul,map_sub,map_one,h,sub_self,zero_mul]

theorem twistEval250 (τ : F →+* ℂ) (z : Option ν → ℂ) :
    (twist250 Z).map (MvPolynomial.eval₂Hom τ z) =
      (1-z none) • Z.map (MvPolynomial.eval₂Hom τ (z ∘ some)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,Matrix.map_apply,
    twist250,Matrix.of_apply,map_mul,map_sub,map_one,MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_rename]

theorem twistSymm250 (hs : Z.IsSymm) : (twist250 Z).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  rw [twist250,Matrix.of_apply,Matrix.of_apply,hs.apply i j]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.twist250
#print axioms Erdos366.Skeleton.Neutral.twistOne250
#print axioms Erdos366.Skeleton.Neutral.twistEval250
#print axioms Erdos366.Skeleton.Neutral.twistSymm250
