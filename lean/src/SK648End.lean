import SK637End
import A6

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


open Matrix Erdos366.A6
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {ι : Type} [LinearOrder ι] [Fintype ι]
local notation "ℳ" => Matrix ι ι ℝ
local notation "ℭ" => Matrix ι ι ℂ
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

abbrev lift648 : ℳ →+* ℭ := Complex.ofRealHom.mapMatrix

theorem adj648 (A : ℳ) : lift648 Aᵀ = (lift648 A)ᴴ := by
  ext i j
  change (A j i : ℂ) = star (A j i : ℂ)
  simp

theorem real648 (A : ℳ) : (lift648 A).map star = lift648 A := by
  ext i j
  change star (A i j : ℂ) = (A i j : ℂ)
  simp

theorem inverse648 {A : ℳ} (hu : IsUnit A) : lift648 A⁻¹ = (lift648 A)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← map_mul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),map_one]

theorem gram648 {A : ℳ} (hu : IsUnit A) : ((lift648 A)ᴴ * lift648 A).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_iff_isUnit.mpr (hu.map lift648))

theorem factors648 (s : Bands ι) {G₀ K L₀ U : ℳ} (ha : s.admissible G₀ K L₀ U) :
    let A := lift648 G₀
    let B := lift648 K
    let T := lift648 L₀
    let V := lift648 U
    A.PosDef ∧ B.IsSymm ∧ (A - Bᴴ * (A.map star)⁻¹ * B).PosDef ∧
      A = Vᴴ⁻¹ * V⁻¹ ∧ Tᴴ * T = A - Bᴴ * (A.map star)⁻¹ * B := by
  obtain ⟨_,ks,gp,pd,gu,gl,_⟩ := ha
  have hu : IsUnit U := by
    have h := gp.isUnit
    rw [gu] at h
    exact isUnit_nonsing_inv_iff.mp (isUnit_of_mul_isUnit_right h)
  have hl : IsUnit L₀ := by
    have h := pd.isUnit
    rw [gl] at h
    exact isUnit_of_mul_isUnit_right h
  have ks' : (lift648 K).IsSymm := by
    change lift648 Kᵀ = lift648 K
    rw [ks.eq]
  have hk : (lift648 K)ᴴ = lift648 K := by rw [← adj648,ks.eq]
  have h₁ := congrArg lift648 gu
  rw [map_mul,adj648,inverse648 hu,conjTranspose_nonsing_inv] at h₁
  have h₂ := congrArg lift648 gl
  rw [map_sub,map_mul,map_mul,map_mul,adj648,inverse648 gp.isUnit] at h₂
  have h₃ : (lift648 L₀)ᴴ * lift648 L₀ = lift648 G₀ -
      (lift648 K)ᴴ * ((lift648 G₀).map star)⁻¹ * lift648 K := by
    rw [hk,real648]
    exact h₂.symm
  refine ⟨?_,ks',?_,h₁,h₃⟩
  · rw [h₁,← conjTranspose_nonsing_inv,← inverse648 hu]
    exact gram648 (isUnit_nonsing_inv_iff.mpr hu)
  · rw [← h₃]
    exact gram648 hl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lift648
#print axioms Erdos366.Skeleton.Neutral.adj648
#print axioms Erdos366.Skeleton.Neutral.real648
#print axioms Erdos366.Skeleton.Neutral.inverse648
#print axioms Erdos366.Skeleton.Neutral.gram648
#print axioms Erdos366.Skeleton.Neutral.factors648
