import SK382Pair
import SK342End
import SK341End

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


open scoped Matrix.Norms.L2Operator
variable {A : Type} [CommRing A] (φ : A →+* ℂ)

theorem evalVec383 (C : Fin 2 → ℝ) (a b : A) (w : Raw337 A) :
    one251 C (φ ∘ line382 (twist337 a b w)) =
      ![(Real.exp (-C 0):ℂ)*φ a*φ w.u,(Real.exp (-C 1):ℂ)*φ b*φ w.v] := by
  funext i
  fin_cases i <;> simp [one251,line382,twist337,mul_assoc]

theorem evalMat383 (D a b : A) (w : Raw337 A) :
    ((1-D) • matrix382 (twist337 a b w).x).map φ =
      swap292 ((1-φ D)*(φ a*φ b*φ w.x)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply,matrix382,swap292,twist337]

theorem scale383 (C : Fin 2 → ℝ) (D a b : A) (w : Raw337 A) :
    two251 C (((1-D) • matrix382 (twist337 a b w).x).map φ) =
      swap292 (((Real.exp (-C 0):ℂ)*φ a)*((Real.exp (-C 1):ℂ)*φ b)*((1-φ D)*φ w.x)) := by
  rw [evalMat383]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [two251,swap292] <;> ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.evalVec383
#print axioms Erdos366.Skeleton.Neutral.evalMat383
#print axioms Erdos366.Skeleton.Neutral.scale383
