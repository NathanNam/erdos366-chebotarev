import R59Realize

namespace Erdos366.ConeBridge
open Erdos366.Prices.Other NumberField
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def ExactBudget {D X K ν : Type} [Field K] [Fintype D] [Fintype X]
    (t : ℝ) (v : InfinitePlace K) (p : Present K (D × X) ν) : Prop :=
  ∃ b : D → (Option ν → ℂ) → ℝ, (∀ d, ContinuousOn (b d) (Rear.torus t p)) ∧
    (∀ z ∈ Rear.torus t p, ∀ d,
      Real.sqrt (∑ x, ‖MvPolynomial.eval₂ v.embedding z (p.S (d,x))‖ ^ 2) ≤
        Real.exp (b d z)) ∧
    p.M = Real.log (Fintype.card D) / 2 +
      sSup ((fun z => ∑ d, (Fintype.card D : ℝ)⁻¹ * b d z) '' Rear.torus t p)

theorem bounds_of_exact {D X K ν : Type} [Field K] [NumberField K] [Fintype D] [Fintype X]
    {t : ℝ} {v : InfinitePlace K} {p : Present K (D × X) ν}
    (h : ExactBudget t v p) : Rear.Bounds t v p := by
  obtain ⟨b,hc,hn,hm⟩ := h
  have hc' : ContinuousOn (fun z => ∑ d, (Fintype.card D : ℝ)⁻¹ * b d z) (Rear.torus t p) :=
    continuousOn_finsetSum _ fun d _ => continuousOn_const.mul (hc d)
  have hb := ((Rear.compact_torus t p).image_of_continuousOn hc').bddAbove
  refine ⟨b,hc,fun z hz => ⟨fun d => ?_,?_⟩⟩
  · rw [two_mul,Real.exp_add,← sq]
    exact (Real.sqrt_le_left (Real.exp_nonneg _)).mp (hn z hz d)
  · rw [hm]
    exact add_le_add le_rfl (le_csSup hb (Set.mem_image_of_mem _ hz))

end
end Erdos366.ConeBridge
