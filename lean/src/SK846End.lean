import SK809End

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


open Finset Matrix Erdos366.Chain Erdos366.Noise
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
variable {C : Type} [Fintype C] [DecidableEq C] {F : C → Type}
    [∀ i, Fintype (F i)]

variable (M : ∀ i, Matrix (F i) (F i) ℂ)

theorem action846 (x : (Σ i, F i) → ℂ) (k : C) (j : F k) :
    (blockDiagonal' M *ᵥ x) ⟨k,j⟩ =
      (M k *ᵥ (fun t => x ⟨k,t⟩)) j := by
  simp only [mulVec,dotProduct,Fintype.sum_sigma]
  rw [Fintype.sum_eq_single k]
  · simp only [blockDiagonal'_apply_eq]
  intro l hl
  exact sum_eq_zero fun t _ => by rw [blockDiagonal'_apply_ne _ _ _ hl.symm,zero_mul]

theorem quadratic846 (x y : (Σ i, F i) → ℂ) :
    x ⬝ᵥ blockDiagonal' M *ᵥ y = ∑ k, ((fun j => x ⟨k,j⟩) ⬝ᵥ
      M k *ᵥ (fun j => y ⟨k,j⟩)) := by
  rw [dotProduct,Fintype.sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  rw [dotProduct]
  exact sum_congr rfl fun j _ => by rw [action846]

theorem positive846 (hp : ∀ i, (M i).PosDef) : (blockDiagonal' M).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_blockDiagonal'_iff.mpr (fun i => (hp i).1))
  intro x hx
  rw [quadratic846]
  have he : ∃ k, (fun j => x ⟨k,j⟩) ≠ 0 := by
    by_contra! h
    apply hx
    funext z
    exact congrFun (h z.1) z.2
  obtain ⟨k,hk⟩ := he
  refine sum_pos' (fun i _ => ?_) ⟨k,mem_univ _,(hp k).dotProduct_mulVec_pos hk⟩
  exact (hp i).posSemidef.dotProduct_mulVec_nonneg _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.action846
#print axioms Erdos366.Skeleton.Neutral.quadratic846
#print axioms Erdos366.Skeleton.Neutral.positive846
