import SK154End
import FitLimits
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The distance of a row from the preceding rows equals the largest
absolute evaluation on their common kernel in the Euclidean unit ball.
The column pairing is bilinear, so its representing vector is conjugated. -/
namespace Erdos366.Skeleton.Neutral
open Erdos366.GraphFit
open scoped Classical ComplexConjugate InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000

variable {C J : Type} [Fintype C]

def dualColumn (u : EuclideanSpace ℂ C) (c : C) : ℂ := conj (u c)

theorem dualColumn_pair (u v : EuclideanSpace ℂ C) :
    (∑ c, v c * dualColumn u c) = inner ℂ u v := by
  simp [dualColumn,PiLp.inner_apply,RCLike.inner_apply]

theorem dualColumn_norm (u : EuclideanSpace ℂ C) :
    (∑ i, ‖dualColumn u i‖^2) = ‖u‖^2 := by
  simp [dualColumn, EuclideanSpace.norm_sq_eq]

/-- The normalized projection residual attains its own length.
A zero residual admits the zero test, including in dimension zero. -/
theorem dualWitness (V : Submodule ℂ (EuclideanSpace ℂ C)) (y : EuclideanSpace ℂ C) :
    ∃ z ∈ Vᗮ, ‖z‖ ≤ 1 ∧ ‖inner ℂ z y‖ = ‖y - V.starProjection y‖ := by
  let r := y - V.starProjection y
  have hr : r ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal y
  have he : inner ℂ r y = inner ℂ r r := by
    conv_rhs =>
      arg 2
      unfold r
    rw [inner_sub_right,Submodule.inner_left_of_mem_orthogonal
      (V.starProjection_apply_mem y) hr,sub_zero]
  by_cases h0 : ‖r‖ = 0
  · exact ⟨0,Vᗮ.zero_mem,by simp,by change ‖inner ℂ 0 y‖ = ‖r‖; simp [h0]⟩
  let c : ℂ := (‖r‖:ℂ)⁻¹
  have hc : ‖c‖ * ‖r‖ = 1 := by
    rw [show c = (‖r‖:ℂ)⁻¹ from rfl, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg r), inv_mul_cancel₀ h0]
  refine ⟨c • r,Vᗮ.smul_mem c hr,by rw [norm_smul,hc],?_⟩
  rw [inner_smul_left,he,norm_mul,RCLike.norm_conj,← inner_self_re_eq_norm,
    inner_self_eq_norm_mul_norm,← mul_assoc,hc,one_mul]

theorem dualPeak (a : J → C → ℂ) (before : J → Prop) (j : J) :
    Metric.infDist (WithLp.toLp 2 (a j) : EuclideanSpace ℂ C)
      ((Submodule.span ℂ {z : EuclideanSpace ℂ C | ∃ i, before i ∧ z = WithLp.toLp 2 (a i)}) :
        Set (EuclideanSpace ℂ C)) =
    peak (fun w => ∑ i, ‖w i‖^2) (fun w => ∀ i, before i → (∑ c, a i c * w c) = 0) (a j) := by
  let row (i : J) : EuclideanSpace ℂ C := WithLp.toLp 2 (a i)
  let V := Submodule.span ℂ {z : EuclideanSpace ℂ C | ∃ i, before i ∧ z = row i}
  let T := readings (fun w => ∑ i, ‖w i‖^2)
    (fun w => ∀ i, before i → (∑ c, a i c * w c) = 0) (a j)
  have pair (z : EuclideanSpace ℂ C) (i : J) :
      (∑ c, a i c * dualColumn z c) = inner ℂ z (row i) := dualColumn_pair z (row i)
  have upper : ∀ v ∈ T, v ≤ Metric.infDist (row j) (V : Set (EuclideanSpace ℂ C)) := by
    rintro _ ⟨w,hw,hv,rfl⟩
    let z : EuclideanSpace ℂ C := WithLp.toLp 2 (fun c => conj (w c))
    have hz : dualColumn z = w := by
      funext c
      change conj (conj (w c)) = w c
      exact starRingEnd_self_apply _
    have hn : ‖z‖ ≤ 1 := by
      dsimp only at hw
      rw [← hz,dualColumn_norm] at hw
      nlinarith
    have hV : V ≤ (Submodule.span ℂ {z})ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change row i ∈ (Submodule.span ℂ {z})ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right,← pair,hz]
      exact hv i hi
    apply (Metric.le_infDist ⟨0,V.zero_mem⟩).mpr
    intro y hy
    have hy' : inner ℂ z y = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hV hy)
    rw [dist_eq_norm,← hz,pair,← sub_zero (inner ℂ z (row j)),← hy',← inner_sub_right]
    exact (norm_inner_le_norm z _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
  obtain ⟨z,hz,hn,he⟩ := dualWitness V (row j)
  have att : ‖row j - V.starProjection (row j)‖ ∈ T := by
    refine ⟨dualColumn z,?_,?_,?_⟩
    · dsimp only
      rw [dualColumn_norm]
      exact pow_le_one₀ (norm_nonneg _) hn
    · intro i hi
      rw [pair]
      have hm : row i ∈ V := Submodule.subset_span (show row i ∈
        {u : EuclideanSpace ℂ C | ∃ k, before k ∧ u = row k} from ⟨i,hi,rfl⟩)
      exact Submodule.inner_left_of_mem_orthogonal hm hz
    · rw [pair,he]
  change Metric.infDist (row j) (V : Set (EuclideanSpace ℂ C)) = sSup T
  refine le_antisymm ?_ (csSup_le ⟨_,att⟩ upper)
  refine le_trans ?_ (le_csSup ⟨_,upper⟩ att)
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (V.starProjection_apply_mem _)

end
end Erdos366.Skeleton.Neutral

#print axioms Erdos366.Skeleton.Neutral.dualPeak
