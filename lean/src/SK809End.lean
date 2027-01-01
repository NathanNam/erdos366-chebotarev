import SK807End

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


open Matrix Erdos366.Chain Erdos366.Noise Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {D F I : Type} [Fintype D] [Fintype F] [DecidableEq D] [DecidableEq F]
  (σ : D ≃ F) (w : Link I F)
set_option maxHeartbeats 3800000
set_option maxRecDepth 22000

theorem residual809 :
    w.G.submatrix σ σ - (w.K.submatrix σ σ)ᴴ *
      ((w.G.submatrix σ σ).map star)⁻¹ * w.K.submatrix σ σ =
      (w.G - w.Kᴴ * (w.G.map star)⁻¹ * w.K).submatrix σ σ := by
  change w.G.submatrix σ σ - w.Kᴴ.submatrix σ σ *
    ((w.G.map star).submatrix σ σ)⁻¹ * w.K.submatrix σ σ = _
  rw [inv_submatrix_equiv,submatrix_mul_equiv,submatrix_mul_equiv]
  rfl

def rename809 : Link I D where
  e := w.e ∘ σ
  l := w.l ∘ σ
  U := w.U.submatrix σ σ
  L := w.L.submatrix σ σ
  G := w.G.submatrix σ σ
  K := w.K.submatrix σ σ
  gp := w.gp.submatrix σ.injective
  ks := by
    change w.Kᵀ.submatrix σ σ = w.K.submatrix σ σ
    rw [w.ks.eq]
  pd := by rw [residual809]; exact w.pd.submatrix σ.injective
  gu := by
    change w.G.submatrix σ σ = (w.Uᴴ.submatrix σ σ)⁻¹ * (w.U.submatrix σ σ)⁻¹
    rw [inv_submatrix_equiv,inv_submatrix_equiv,submatrix_mul_equiv,← w.gu]
  gl := by
    rw [residual809]
    change w.Lᴴ.submatrix σ σ * w.L.submatrix σ σ = _
    rw [submatrix_mul_equiv,w.gl]
  hi := w.hi.comp σ.injective
  hu := fun i j hn => w.hu (σ i) (σ j) hn

theorem sameTrace809 : (rename809 σ w).G.trace = w.G.trace :=
  σ.sum_comp (fun i => w.G i i)

omit [DecidableEq D] [DecidableEq F] in
theorem sameDot809 (M : Matrix F F ℂ) (x y : F → ℂ) :
    (x ∘ σ) ⬝ᵥ M.submatrix σ σ *ᵥ (y ∘ σ) = x ⬝ᵥ M *ᵥ y := by
  rw [submatrix_mulVec_equiv]
  have h : (y ∘ σ) ∘ σ.symm = y := by ext; simp
  rw [h]
  exact σ.sum_comp (fun i => x i * (M *ᵥ y) i)

theorem sameCost809 {X : Type} [Fintype X] (x : X → F → ℂ) :
    charge746 (rename809 σ w) (fun a => x a ∘ σ) = charge746 w x := by
  have ht (a : X) : star (x a ∘ σ) = star (x a) ∘ σ := rfl
  rw [charge746,charge746,sameTrace809]
  simp only [ht,rename809,sameDot809]

theorem sameTax809 (p q : F → ℝ) :
    tax807 (p ∘ σ) (q ∘ σ) (rename809 σ w) = tax807 p q w := by
  rw [tax807,tax807]
  exact congrArg₂ (· - ·) (σ.sum_comp fun i => head758 (p i) - head758 (q i))
    (σ.sum_comp fun i => p i * Real.log (w.L i i).re + q i * Real.log (w.U i i).re)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residual809
#print axioms Erdos366.Skeleton.Neutral.rename809
#print axioms Erdos366.Skeleton.Neutral.sameTrace809
#print axioms Erdos366.Skeleton.Neutral.sameDot809
#print axioms Erdos366.Skeleton.Neutral.sameCost809
#print axioms Erdos366.Skeleton.Neutral.sameTax809
