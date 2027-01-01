import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact

namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {n : Type}

def eTrunc (g : MvPolynomial n ℂ) (N : ℕ) : MvPolynomial n ℂ :=
  ∑ j ∈ Finset.range N, MvPolynomial.C ((j.factorial : ℂ)⁻¹) * g^j

/-- The exponential truncations converge uniformly on each product of
circles, including coordinates restricted to radius zero. -/
theorem trunc_uniform [Fintype n] (g : MvPolynomial n ℂ) (r : n → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ z : n → ℂ, (∀ i, ‖z i‖ = r i) →
      ‖MvPolynomial.eval z (eTrunc g N) - Complex.exp (MvPolynomial.eval z g)‖ < ε := by
  let D := Set.univ.pi fun i => Metric.sphere (0 : ℂ) (r i)
  have hD : IsCompact D := isCompact_univ_pi fun i => isCompact_sphere _ _
  let : CompactSpace (↥D) := isCompact_iff_compactSpace.mp hD
  let u : C(↥D,ℂ) := ⟨fun z => MvPolynomial.eval z.val g,
    g.continuous_eval.comp continuous_subtype_val⟩
  have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) u
  rw [NormedSpace.expSeries_apply_eq'] at h
  filter_upwards [Metric.tendsto_nhds.mp h.tendsto_sum_nat ε hε] with N hN
  intro z hz
  have hz' : z ∈ D := fun i _ => by rw [Metric.mem_sphere,dist_zero_right,hz]
  let x : ↥D := ⟨z,hz'⟩
  have hdist := (ContinuousMap.dist_apply_le_dist x).trans_lt hN
  have hem : (NormedSpace.exp u) x = Complex.exp (MvPolynomial.eval z g) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
      (continuous_id.eval_const x) u
  rw [dist_eq_norm,hem,ContinuousMap.sum_apply] at hdist
  simpa only [eTrunc,map_sum,map_mul,map_pow,MvPolynomial.eval_C,ContinuousMap.smul_apply,
    ContinuousMap.pow_apply,smul_eq_mul,u,ContinuousMap.coe_mk,x] using hdist
end
end Erdos366.Hermite

