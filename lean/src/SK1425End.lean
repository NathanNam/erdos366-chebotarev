import SK1424End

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


open InnerProductSpace Module Matrix
open scoped ComplexConjugate Matrix
set_option maxHeartbeats 2500000
variable {ι : Type} [Fintype ι] [LinearOrder ι]
    (r : ι → EuclideanSpace ℂ ι)

open Finset

theorem positive1425 [LocallyFiniteOrderBot ι] [WellFoundedLT ι]
    (hl : LinearIndependent ℂ r) (i : ι) :
    inner ℂ (gramSchmidtOrthonormalBasis finrank_euclideanSpace r i) (r i) =
      (‖gramSchmidt ℂ r i‖ : ℂ) := by
  have hn : (‖gramSchmidt ℂ r i‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hl))
  have hu : gramSchmidtNormed ℂ r i ≠ 0 :=
    (gramSchmidtNormed_linearIndependent hl).ne_zero i
  have hk : inner ℂ (gramSchmidt ℂ r i) (r i) = (‖gramSchmidt ℂ r i‖ : ℂ) ^ 2 := by
    rw [gramSchmidt_def'' ℂ r i, inner_add_right, inner_self_eq_norm_sq_to_K, inner_sum]
    rw [sum_eq_zero, add_zero]
    · rfl
    intro j hj
    rw [inner_smul_right, gramSchmidt_orthogonal ℂ r (mem_Iio.mp hj).ne',mul_zero]
  rw [gramSchmidtOrthonormalBasis_apply _ hu,gramSchmidtNormed,inner_smul_left,hk]
  change conj ((‖gramSchmidt ℂ r i‖ : ℂ)⁻¹) * _ = _
  rw [map_inv₀,Complex.conj_ofReal,sq,inv_mul_cancel_left₀ hn]

theorem ordered1425 (hl : LinearIndependent ℂ r) :
    ∃ B : Matrix ι ι ℂ,
      (∀ i j, j < i → B i j = 0) ∧
      (∀ i, 0 < (B i i).re ∧ (B i i).im = 0) ∧
      ∀ i j, (Bᴴ * B) i j = inner ℂ (r i) (r j) := by
  let : LocallyFiniteOrderBot ι :=
    ⟨fun i => univ.filter (· < i),fun i => univ.filter (· ≤ i),by simp,by simp⟩
  let q := gramSchmidtOrthonormalBasis finrank_euclideanSpace r
  refine ⟨Matrix.of fun i j => inner ℂ (q i) (r j),?_,?_,?_⟩
  · exact fun _ _ h => gramSchmidtOrthonormalBasis_inv_triangular finrank_euclideanSpace r h
  · intro i
    simp only [Matrix.of_apply,q,positive1425 r hl,Complex.ofReal_re,Complex.ofReal_im]
    exact ⟨norm_pos_iff.mpr (gramSchmidt_ne_zero i hl),trivial⟩
  · intro i j
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
      ← starRingEnd_apply,inner_conj_symm]
    exact q.sum_inner_mul_inner (r i) (r j)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.positive1425
#print axioms Erdos366.Skeleton.Neutral.ordered1425
