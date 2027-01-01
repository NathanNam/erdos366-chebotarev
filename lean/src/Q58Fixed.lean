import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.MetricSpace.Contracting

namespace Erdos366.Change
open Matrix
open scoped Matrix.Norms.L2Operator Classical
noncomputable section
set_option autoImplicit false

variable {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}

/-- Spectral 4121–4126. Take the fixed point in Euclidean space, so
the contraction constant is the operator norm used for the matrices. -/
theorem solution (hx : ‖X‖ < 1) (W : n → ℂ) :
    ∃! v : n → ℂ, v + X *ᵥ star v = W := by
  let e := EuclideanSpace.equiv n ℂ
  let f : EuclideanSpace ℂ n → EuclideanSpace ℂ n :=
    fun x => e.symm (W - X *ᵥ star (e x))
  have hc (x : EuclideanSpace ℂ n) : ‖e.symm (star (e x))‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    change Real.sqrt (∑ i, ‖star (e x) i‖ ^ 2) = _
    simp only [Pi.star_apply, norm_star]
    rfl
  have hf : ContractingWith ‖X‖₊ f := by
    refine ⟨NNReal.coe_lt_coe.mp hx, lipschitzWith_iff_norm_sub_le.mpr ?_⟩
    intro x y
    simp only [f, ← map_sub, sub_sub_sub_cancel_left, ← Matrix.mulVec_sub, ← star_sub]
    have h := X.l2_opNorm_mulVec (e.symm (star (e (y-x))))
    rw [hc, norm_sub_rev] at h
    exact h
  have he (x : EuclideanSpace ℂ n) :
      Function.IsFixedPt f x ↔ e x + X *ᵥ star (e x) = W := by
    rw [Function.IsFixedPt, ← e.injective.eq_iff]
    dsimp only [f]
    rw [e.apply_symm_apply, sub_eq_iff_eq_add, eq_comm]
  refine ⟨e (ContractingWith.fixedPoint f hf), (he _).mp hf.fixedPoint_isFixedPt, ?_⟩
  intro v hv
  have h : Function.IsFixedPt f (e.symm v) := (he _).mpr (by simpa using hv)
  exact (e.apply_symm_apply v).symm.trans (congrArg e (hf.fixedPoint_unique h))

/-- The real quadratic form of Spectral 4124, extended by zero outside
the open operator ball. -/
def Q (X : Matrix n n ℂ) (W : n → ℂ) : ℝ :=
  if hx : ‖X‖ < 1 then (star (solution hx W).exists.choose ⬝ᵥ W).re else 0

theorem Q_eq (hx : ‖X‖ < 1) {W v : n → ℂ} (hv : v + X *ᵥ star v = W) :
    Q X W = (star v ⬝ᵥ W).re := by
  rw [Q, dite_eq_left hx, (solution hx W).unique (solution hx W).exists.choose_spec hv]

end
end Erdos366.Change
