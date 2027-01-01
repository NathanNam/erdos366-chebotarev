import SK251Scale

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


open Erdos366.Hermite Erdos366.Change Matrix
open scoped Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] (C : I → ℝ) (b : ℕ) (y : I → ℂ) (Z : Matrix I I ℂ)

theorem radii251 (hb : 0 < b) (k : I →₀ ℕ) (z : I → ℂ)
    (hz : ∀ i, ‖z i‖ = Real.sqrt (k i) / (Real.exp (C i) / Real.sqrt b)) :
    (∑ i, ‖argument251 C b z i‖^2) = ∑ i, (k i : ℝ) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : 0 < Real.exp (C i) / Real.sqrt b := by positivity
  rw [argument251,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,hz,
    mul_div_cancel₀ _ hp.ne',Real.sq_sqrt (by positivity)]

/-- Independent Cauchy radii for the different markers. The matrix
needs to be contractive only after the two-sided diagonal scaling. -/
theorem coefficient251 (hb : 0 < b) (hs : Z.IsSymm) (hn : ‖two251 C Z‖ < 1)
    (k : I →₀ ℕ) :
    ‖eCoeff (generator b y Z) k‖ *
      (∏ i, (Real.sqrt (k i) / (Real.exp (C i) / Real.sqrt b)) ^ k i) ≤
      Real.exp ((b : ℝ)*Erdos366.Change.Q (two251 C Z) (one251 C y)/2 +
        (∑ i, (k i : ℝ))/2) := by
  apply exp_coeff_bound _ (generator_constant b y Z) k
    (fun i => Real.sqrt (k i) / (Real.exp (C i) / Real.sqrt b)) (fun _ => by positivity)
  intro z hz
  rw [rescale251 C b y Z hb z]
  have h := gaussian_bound (one251 C y) (argument251 C b z) (two251 C Z) (symm251 C Z hs) hn b
  rw [radii251 C b hb k z hz,add_div] at h
  exact h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.radii251
#print axioms Erdos366.Skeleton.Neutral.coefficient251
