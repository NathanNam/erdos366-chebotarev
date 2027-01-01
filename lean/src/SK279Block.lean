import SK251End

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


/-- Effective off-diagonal entry of a single paired block after the
common scalar and both real coordinate rescalings. -/
def vertex279 {ι R : Type} [Semiring R] (C : Fin 2 × ι → ℝ)
    (c : ι → R) (φ : R →+* ℂ) (z : ℂ) (k : ι) : ℂ :=
  (1-z) * φ (c k) * (Real.exp (-C (0,k)) : ℂ) * (Real.exp (-C (1,k)) : ℂ)

/-- Evaluation and diagonal rescaling preserve the independent pairs. -/
theorem block279 {ι R : Type} [Semiring R] [DecidableEq ι] (C : Fin 2 × ι → ℝ)
    (c : ι → R) (φ : R →+* ℂ) (z : ℂ) :
    two251 C ((1-z) • (Matrix.blockDiagonal (fun k => !![(0:R),c k;c k,0])).map φ) =
      Matrix.blockDiagonal (fun k => !![(0:ℂ),vertex279 C c φ z k;vertex279 C c φ z k,0]) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [two251, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  by_cases h : k = l
  · subst l
    rw [Matrix.blockDiagonal_apply_eq, Matrix.blockDiagonal_apply_eq]
    fin_cases i <;> fin_cases j <;> simp [vertex279] <;> ring
  · rw [Matrix.blockDiagonal_apply_ne _ _ _ h, Matrix.blockDiagonal_apply_ne _ _ _ h]
    simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.vertex279
#print axioms Erdos366.Skeleton.Neutral.block279
