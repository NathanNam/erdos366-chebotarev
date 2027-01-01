import V57Ring
import Mathlib.Analysis.Normed.Algebra.Exponential
namespace Erdos366.Phase
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {X : Type} [TopologicalSpace X] {A : ClosedRing X}
variable {f g : X → ℂ}
variable [CompactSpace X]

theorem ring_exp {u : C(X,ℂ)} (hu : u ∈ A.sub) : NormedSpace.exp u ∈ A.sub := by
  have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) u
  rw [NormedSpace.expSeries_apply_eq'] at h
  apply A.closed.mem_of_tendsto h
  filter_upwards with s
  apply A.sub.sum_mem
  intro n _
  let c : ℂ := (n.factorial : ℂ)⁻¹
  change c • u ^ n ∈ A.sub
  have he : c • u ^ n = ContinuousMap.const X c * u ^ n := by ext; rfl
  rw [he]
  exact A.sub.mul_mem (A.constants _) (A.sub.pow_mem hu _)

theorem ap_exp (h : Ap A f) : Ap A (fun x => Complex.exp (f x)) := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨_,ring_exp hu,fun x => ?_⟩
  dsimp only
  rw [← he x,Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
    (continuous_id.eval_const x) u

theorem ap_target (h : Ap A f) :
    Ap A (fun x => Complex.exp (-(f x) / 2) - 1) := by
  have hn : Ap A (fun x => -(f x) / 2) := by
    simp only [div_eq_mul_inv,← zero_sub]
    exact ap_mul (ap_sub (ap_const _) h) (ap_const _)
  exact ap_sub (ap_exp hn) (ap_const _)

end
end Erdos366.Phase
