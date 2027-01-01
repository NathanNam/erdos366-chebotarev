import SK1158Power
import N57Roots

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


open Erdos366.Noise Finset Real
open scoped RealInnerProductSpace BigOperators
set_option maxHeartbeats 2000000

theorem noise1158 {B : Type} [Fintype B] [Nonempty B] {w : B → ℂ} {θ : ℝ}
    (hw : Moments w θ) (hθ : 0 ≤ θ) (x : ℂ) :
    (𝔼 j, ‖x + w j‖^2) ≤ (1+θ)*(1+‖x‖^2) := by
  have he : (𝔼 j, ⟪x,w j⟫) = ⟪x, (θ:ℂ)⟫ := by
    rw [Fintype.expect_eq_sum_div_card,← inner_sum,← hw.first]
    unfold Erdos366.Noise.mean
    rw [show ((Fintype.card B:ℂ)⁻¹ * ∑ j, w j) =
       ((Fintype.card B:ℝ)⁻¹ • ∑ j, w j) by simp [Complex.real_smul]]
    rw [real_inner_smul_right, div_eq_inv_mul]
  have hu : ⟪x,(θ:ℂ)⟫ ≤ ‖x‖*θ := by
    simpa [abs_of_nonneg hθ] using real_inner_le_norm x (θ:ℂ)
  simp_rw [norm_add_sq_real,hw.unit,expect_add_distrib,Fintype.expect_const,← mul_expect,he]
  nlinarith only [hu,mul_nonneg hθ (sq_nonneg (‖x‖-1))]

variable {F : Type} [Field F] (P : Finset Nat.Primes) [Nonempty P] (b : ℕ)
    (w : P → F) (hw : ∀ p : P, IsPrimitiveRoot (w p) (gridSize b p.val - 1))

include hw in
theorem wordBound1158 (hb : 2 ≤ b) (σ : F →+* ℂ) (x : ℂ) :
    (𝔼 j : letters996 P b, ‖x + σ (word1135 P b w j)‖^2) ≤
      (1+1/(b:ℝ)^2)*(1+‖x‖^2) := by
  let m := fun p : P => gridSize b p.val
  have hm : ∀ p, b^2 ≤ m p := fun p => (grid_size_least b p.val).2.1
  have ha := alphabet_embedded (m:=m) σ hb hm hw
  have hδ := bias_bounds hb hm
  refine le_trans (le_of_eq ?_) ((noise1158 ha hδ.1 x).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hδ.2.2) (by positivity)))
  symm
  apply Fintype.expect_equiv (match1135 P b)
  intro j
  rw [read1135]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.noise1158
#print axioms Erdos366.Skeleton.Neutral.wordBound1158
