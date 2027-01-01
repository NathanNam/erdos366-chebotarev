import F22End
import OAI.NumberTheory.Beal.Gauss.Power

/-! Prices 2.5, lines 1183–1190. Clearing denominators for a fixed
tensor at arbitrary real placements. -/
namespace Erdos366.Prices.Interp
open Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]

/-- Use one nonzero scalar for every entry of the array. -/
theorem common_multiplier {X : Type} [Finite X] (T : X → A) :
    ∃ c : A, c ≠ 0 ∧ ∀ x, IsIntegral ℤ ((c • T) x) := by
  let := Fintype.ofFinite X
  have he (x : X) : ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ ((d : A) * T x) := by
    simpa only [zsmul_eq_mul] using
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ A).mpr
        (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (T x))).exists_integral_multiple
  choose d hd hi using he
  refine ⟨((∏ x, d x : ℤ) : A), ?_, ?_⟩
  · exact_mod_cast (Finset.prod_ne_zero_iff.mpr (fun x _ => hd x) : (∏ x, d x) ≠ 0)
  · intro x
    rw [Pi.smul_apply, smul_eq_mul, ← Finset.prod_erase_mul _ d (Finset.mem_univ x),
      Int.cast_mul, mul_assoc]
    exact (isIntegral_intCast _).mul (hi x)

/-- Almost sure convergence for one arbitrary tensor. The null set
may depend on its entries and positions. Zero uses the real default. -/
theorem vanishing {G : Functional circleWidth (trivAV A)} {ρ : PairLaws A}
    (h : FirstOrder G ρ) (v : FinPlace ℚ) {X : Type} [Finite X]
    (L : Layout Plane X) (T : X → A) :
    ∀ᵐ q ∂(ρ v : Measure (LocalPair A v 1)),
      Tendsto (fun t : ℝ => t * q.price.real (L.map (t⁻¹ • ·)) T)
        (𝓝[>] (0 : ℝ)) (𝓝 ((G.val L T).unbotD 0)) := by
  rcases eq_or_ne T 0 with rfl | hn
  · apply Eventually.of_forall
    intro q
    have he : G.val L (0 : X → A) = ⊥ := G.zero.mpr rfl
    simp only [FlexPrice.real_zero, mul_zero, he, WithBot.unbotD_bot]
    exact tendsto_const_nhds
  obtain ⟨c,hc,hi⟩ := common_multiplier T
  let U : Test A := ⟨X, inferInstance, L, c • T, smul_ne_zero hc hn, hi⟩
  filter_upwards [countable_values h v (fun _ : Unit => U)] with q hq
  have hs : G.val L (c • T) = G.val L T := by
    rw [G.scalar_all, trivAV_eq_one hc]
    simp [logBot]
  have hl : Tendsto (fun t : ℝ => t * q.price.real (L.map (t⁻¹ • ·)) (c • T))
      (𝓝[>] (0 : ℝ)) (𝓝 ((G.val L (c • T)).unbotD 0)) := hq ()
  rw [hs] at hl
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hsub := hl.sub (ht.mul_const (Real.log (q.av c)))
  rw [zero_mul, sub_zero] at hsub
  refine hsub.congr (fun t => ?_)
  rw [real_smul _ _ hc hn, mul_add, add_sub_cancel_left]

end
end Erdos366.Prices.Interp
