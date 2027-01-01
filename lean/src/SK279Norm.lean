import SK241Quad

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


open Matrix
open scoped Matrix.Norms.L2Operator

/-- Simultaneous coupling of all pairs is symmetric over the coefficient
type, before evaluation or the choice of scale. -/
theorem symm279 {R ι : Type} [Zero R] [DecidableEq ι] (c : ι → R) :
    (Matrix.blockDiagonal (fun k => !![(0:R),c k;c k,0])).IsSymm := by
  rw [Matrix.IsSymm, Matrix.blockDiagonal_transpose]
  refine congrArg Matrix.blockDiagonal (funext fun k => ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The adjoint product is diagonal, so the joint contraction is
controlled by the largest single pair, independent of the batch size. -/
theorem norm279 {ι : Type} [Fintype ι] [DecidableEq ι] (c : ι → ℂ)
    (h : ∀ k, ‖c k‖ < 1) :
    ‖Matrix.blockDiagonal (fun k => !![(0:ℂ),c k;c k,0])‖ < 1 := by
  let B := fun k => !![(0:ℂ),c k;c k,0]
  have he (k : ι) : (B k)ᴴ * B k = Matrix.diagonal (fun _ => star (c k) * c k) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B,Matrix.mul_apply,Fin.sum_univ_two]
  change ‖Matrix.blockDiagonal B‖ < 1
  apply (sq_lt_one_iff₀ (norm_nonneg _)).mp
  rw [sq,← CStarRing.norm_star_mul_self,Matrix.star_eq_conjTranspose,
    Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
  simp_rw [he]
  rw [Matrix.blockDiagonal_diagonal,Matrix.l2_opNorm_diagonal,pi_norm_lt_iff one_pos]
  intro i
  rw [norm_mul,norm_star,← sq]
  exact (sq_lt_one_iff₀ (norm_nonneg _)).mpr (h i.2)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.symm279
#print axioms Erdos366.Skeleton.Neutral.norm279
