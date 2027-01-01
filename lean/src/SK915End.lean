import SK850End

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


open Matrix Finset Real Erdos366.Chain Erdos366.Noise
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I D : Type} [Fintype D] [DecidableEq D]
set_option maxHeartbeats 5200000
set_option maxRecDepth 28000

theorem diagonal915 (e : D → I) (l r : D → ℝ) (hi : Function.Injective l) (hr : ∀ i, 0 < r i) :
    ∃ w : Link I D, w.e = e ∧ w.l = l ∧
      w.L = diagonal (fun i => (Real.sqrt (r i) : ℂ)) ∧
      w.U = diagonal (fun i => (Real.sqrt (r i) : ℂ)⁻¹) ∧
      w.G = diagonal (fun i => (r i : ℂ)) ∧ w.K = 0 := by
  let A := diagonal (fun i => (Real.sqrt (r i) : ℂ))
  let B := diagonal (fun i => (Real.sqrt (r i) : ℂ)⁻¹)
  let C := diagonal (fun i => (r i : ℂ))
  have ha (i : D) : 0 < (Real.sqrt (r i) : ℂ) := by
    exact_mod_cast Real.sqrt_pos.mpr (hr i)
  have hu : B⁻¹ = A := by
    apply Matrix.inv_eq_right_inv
    unfold B A
    rw [diagonal_mul_diagonal]
    simp [fun i => (ha i).ne']
  have hA : Aᴴ = A := by
    ext i j
    by_cases h : i = j
    · simp [A,h]
    simp [A,h,Ne.symm h]
  have hB : Bᴴ = B := by
    ext i j
    by_cases h : i = j
    · simp [B,h]
    simp [B,h,Ne.symm h]
  have hl : A*A = C := by
    unfold A C
    rw [diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (hr i).le]
  have hc : C.PosDef := PosDef.diagonal fun i => by exact_mod_cast hr i
  have h₀ : (0 : Matrix D D ℂ).IsSymm := by simp [Matrix.IsSymm]
  have hp : (C - (0 : Matrix D D ℂ)ᴴ * (C.map star)⁻¹ * 0).PosDef := by simpa using hc
  have hg : C = Bᴴ⁻¹ * B⁻¹ := by rw [hB,hu,hl]
  have ht : Aᴴ * A = C - (0 : Matrix D D ℂ)ᴴ * (C.map star)⁻¹ * 0 := by simp [hA,hl]
  have ho (i j : D) (hn : B i j ≠ 0) : l i ≤ l j := by
    by_cases he : i = j
    · exact le_of_eq (congrArg l he)
    exact (hn (diagonal_apply_ne _ he)).elim
  exact ⟨⟨e,l,B,A,C,0,hc,h₀,hp,hg,ht,hi,ho⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.diagonal915
