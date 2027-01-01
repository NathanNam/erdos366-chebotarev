import SK212End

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


/-- Two endpoint upper bounds give the upper envelope by convexity.
The lower test at zero and the upper bound at the reflected point
supply the opposite inequality, including at the endpoints. -/
theorem three245 {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {D A c s : ℝ} (hD : 0 < D) (hA : 0 ≤ A)
    (hl : f (-D) - (c + (-D)*s) ≤ A)
    (hr : f D - (c + D*s) ≤ A) (hc : c - f 0 ≤ A) :
    ∀ u : ℝ, |u| ≤ D → |f u - (c+u*s)| ≤ 3*A := by
  have upper (u : ℝ) (hu : |u| ≤ D) : f u - (c+u*s) ≤ A := by
    obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
    let a := (D-u)/(2*D)
    let b := (D+u)/(2*D)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hu₂) (by positivity)
    have hb : 0 ≤ b := div_nonneg (by linarith only [hu₁]) (by positivity)
    have hab : a+b = 1 := by
      dsimp only [a,b]
      field_simp
      ring
    have hz : a*(-D) + b*D = u := by
      dsimp only [a,b]
      field_simp
      ring
    have h := hf.2 (Set.mem_univ (-D)) (Set.mem_univ D) ha hb hab
    simp only [smul_eq_mul,hz] at h
    linarith only [h, mul_le_mul_of_nonneg_left hl ha, mul_le_mul_of_nonneg_left hr hb,
      congrArg (fun t : ℝ => t*(A+c)) hab, congrArg (fun t : ℝ => t*s) hz]
  intro u hu
  have mid := hf.2 (Set.mem_univ u) (Set.mem_univ (-u))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show (1:ℝ)/2*u + 1/2*(-u) = 0 by ring] at mid
  have neg := upper (-u) (by rw [abs_neg]; exact hu)
  exact abs_le.mpr ⟨by linarith only [mid,hc,neg], by linarith only [upper u hu,hA]⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.three245
