/-
Lemmas copied from Mathlib master (commit 61e98f632101feebd747533ec2eaa116c1c7bd25, 24 December 2026)
that are absent from the Mathlib revision d13f23b723b8a846827a245b89c10fc7d3f11612 pinned by this
project, as needed by `PntWienerIkehara` (Mathlib's `Mathlib/NumberTheory/LSeries/WienerIkehara.lean`).
Mathlib is released under the Apache 2.0 license; see the headers of the files named in each block for
their copyright holders and authors. Statements and proofs are unchanged unless a comment says otherwise.
-/
module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.Fourier.Notation
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.NumberTheory.LSeries.SumCoeff
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import PntCompat

@[expose] public noncomputable section

/-! ### From `Mathlib/Topology/Algebra/Support.lean` -/

section Support
open Function Set Filter Topology
variable {α β : Type*} [TopologicalSpace α] [One β] {f : α → β}

@[to_additive]
theorem hasCompactMulSupport_mulIndicator {s : Set α} (hs : IsCompact (closure s)) :
    HasCompactMulSupport (s.mulIndicator f) :=
  hs.of_isClosed_subset isClosed_closure (closure_mono mulSupport_mulIndicator_subset)

end Support

/-! ### From `Mathlib/Analysis/Fourier/Notation.lean` -/

namespace FourierTransform
open scoped FourierTransform
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] [FourierTransform E F] [FourierAdd E F]

@[simp]
theorem fourier_sub (f g : E) : 𝓕 (f - g) = 𝓕 f - 𝓕 g :=
  map_sub (AddMonoidHom.mk' 𝓕 fourier_add) f g

end FourierTransform

/-! ### From `Mathlib/Analysis/SpecialFunctions/Exp.lean` -/

namespace Real
open Asymptotics Bornology Finset Filter Function Metric Set Topology

/-- If `f : ℝ → E` has compact support and vanishes near `0`, then `f ∘ exp` has compact
support. -/
theorem _root_.HasCompactSupport.comp_exp {E : Type*} [Zero E] {f : ℝ → E}
    (hf : HasCompactSupport f) (h : 0 ∉ tsupport f) : HasCompactSupport (f ∘ exp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hf ⊢
  exact ⟨tendsto_exp_atBot <| notMem_tsupport_iff_eventuallyEq.mp h, tendsto_exp_atTop hf.2⟩

end Real

/-! ### From `Mathlib/Topology/Algebra/InfiniteSum/Real.lean` -/

section summable
open Filter Finset NNReal
open scoped Topology

variable {R : Type*} [TopologicalSpace R] {g : ℝ → R} (u v : ℝ) (f : ℕ → R) {x : ℝ}

/-- If `g : ℝ → R` has compact support and `x ≠ 0`, then `n ↦ f n * g (n / x)` vanishes for all
but finitely many `n : ℕ`, hence is summable. -/
theorem HasCompactSupport.summable_mul_natCast_div [NonUnitalNonAssocSemiring R]
    (hg : HasCompactSupport g) (hx : x ≠ 0) : Summable fun n : ℕ ↦ f n * g (n / x) := by
  obtain ⟨M, hM⟩ := hg.isCompact.isBounded.subset_closedBall 0
  refine summable_of_hasFiniteSupport <| (Set.finite_Iic ⌈M * |x|⌉₊).subset fun n hn ↦ ?_
  have := hM (subset_tsupport _ (right_ne_zero_of_mul hn))
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_div, Nat.abs_cast,
    div_le_iff₀ (abs_pos.mpr hx)] at this
  exact Nat.cast_le.mp (this.trans (Nat.le_ceil _))

/-- For `0 < c`, the sum of `f n` over the natural numbers `n` with `n / c ∈ [u, v)`, written as
a `tsum` against an indicator function. -/
theorem tsum_mul_indicator_Ico_natCast_div [NonAssocSemiring R] (hx : 0 < x) :
    ∑' n : ℕ, f n * (Set.Ico u v).indicator 1 (n / x) = ∑ n ∈ Ico ⌈u * x⌉₊ ⌈v * x⌉₊, f n := by
  rw [tsum_eq_sum (s := Ico ⌈u * x⌉₊ ⌈v * x⌉₊)]
  · refine sum_congr rfl fun n hn ↦ ?_
    simp_all [Nat.ceil_le, Nat.lt_ceil, le_div_iff₀, div_lt_iff₀]
  · simp +contextual [Nat.ceil_le, Nat.lt_ceil, le_div_iff₀, div_lt_iff₀, hx]


end summable

/-! ### From `Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean` -/

section ImproperIntegrals
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

lemma integral_cexp_neg_mul_Ioi_neg_log {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (-log x), Complex.exp (-s * u) = (x : ℂ) ^ s / s := by
  rw [integral_exp_mul_complex_Ioi (by simpa using hs), neg_div_neg_eq,
    Complex.cpow_def_of_ne_zero (mod_cast hx.ne'), Complex.ofReal_neg, neg_mul_neg,
    Complex.ofReal_log hx.le, mul_comm s]

end ImproperIntegrals

/-! ### From `Mathlib/Analysis/Fourier/RiemannLebesgueLemma.lean` -/

section RiemannLebesgue
open MeasureTheory Filter Complex Set Module
open scoped Filter Topology Real ENNReal FourierTransform RealInnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- For `0 < x`, the character `t ↦ x ^ (t * I)` of `ℝ` is `t ↦ 𝐞 (t * log x / (2 * π))`. -/
theorem Real.fourierChar_mul_log_div_two_pi {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (𝐞 (t * Real.log x / (2 * π)) : ℂ) = (x : ℂ) ^ (t * I) := by
  rw [Real.fourierChar_apply, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    ← ofReal_log hx.le]
  congr 1
  push_cast
  field

/-- The Riemann-Lebesgue lemma for functions on `ℝ`, in multiplicative form: the integrals
`∫ t, x ^ (t * I) • f t` tend to `0` as `x → ∞`. -/
theorem Real.tendsto_integral_cpow_mul_I_smul_atTop (f : ℝ → E) :
    Tendsto (fun x : ℝ ↦ ∫ t : ℝ, (x : ℂ) ^ (t * I) • f t) atTop (𝓝 0) := by
  have h : Tendsto (fun x ↦ -(log x / (2 * π))) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp
      (tendsto_log_atTop.atTop_div_const (by positivity))).mono_right atBot_le_cocompact
  refine ((zero_at_infty_fourier f).comp h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, fourier_real_eq]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [← mul_div_assoc, Circle.smul_def, fourierChar_mul_log_div_two_pi hx]

end RiemannLebesgue

/-! ### From `Mathlib/MeasureTheory/Integral/IntegralEqImproper.lean` -/

namespace MeasureTheory
open MeasureTheory Filter Set TopologicalSpace Topology
open scoped ENNReal NNReal
variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `f` vanishes in a neighborhood of `a`, then `∫ x in Ioi b, f x ∂μ = ∫ x in Ioi a, f x ∂μ`
for all `b` close enough to `a`. -/
theorem eventually_setIntegral_Ioi_eq_of_eventuallyEq_zero [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [OpensMeasurableSpace α] {f : α → E} {a : α} (hf : f =ᶠ[𝓝 a] 0) :
    ∀ᶠ b in 𝓝 a, ∫ x in Ioi b, f x ∂μ = ∫ x in Ioi a, f x ∂μ := by
  filter_upwards [tendsto_smallSets_iff.mp (tendsto_const_nhds.uIcc tendsto_id) _ hf] with b hb
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  congr 1 with x
  simp only [indicator_apply, mem_Ioi]
  by_cases hx : x ∈ uIcc a b
  · simp [show f x = 0 from hb hx]
  split_ifs with h₁ h₂ h₂ <;> first
    | rfl
    | exact (hx (mem_uIcc.mpr (.inr ⟨h₁.le, not_lt.mp h₂⟩))).elim
    | exact (hx (mem_uIcc.mpr (.inl ⟨h₂.le, not_lt.mp h₁⟩))).elim


end MeasureTheory

/-! ### From `Mathlib/NumberTheory/LSeries/SumCoeff.lean` -/

section LSeriesSummable
open Finset Filter MeasureTheory Complex Asymptotics
open scoped Topology
variable {r : ℝ} {s : ℂ}

/-- If `f` takes nonnegative real values and satisfies the Chebyshev-type bound
`∑ k ∈ range n, f k ≤ C * n` for all `n`, then the L-series `LSeries f` converges at `s : ℂ`
for all `s` such that `1 < s.re`. -/
theorem LSeriesSummable_of_sum_range_le_and_nonneg {f : ℕ → ℝ} {C : ℝ}
    (hO : ∀ n, ∑ k ∈ range n, f k ≤ C * n) (hf : ∀ n, 0 ≤ f n) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ f n) s := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) ?_ hf zero_le_one hs
  refine isBigO_of_le' (c := 2 * C) _ fun n ↦ ?_
  rw [Real.norm_of_nonneg (sum_nonneg fun k _ ↦ hf k), Real.rpow_one, Real.norm_natCast]
  calc
    _ ≤ ∑ k ∈ range (2 * n), f k := sum_le_sum_of_subset_of_nonneg (by grind) fun k _ _ ↦ hf k
    _ ≤ _ := (hO (2 * n)).trans_eq (by grind)

end LSeriesSummable

/-! ### From `Mathlib/Analysis/Calculus/BumpFunction/FiniteDimension.lean` -/

section Cutoff
open Set Metric TopologicalSpace Function MeasureTheory Module
open scoped Pointwise Topology NNReal Convolution ContDiff

/-- A smooth cutoff on `ℝ`: if `a < b ≤ c < d`, there is a smooth function `ψ` with compact
support contained in `Ioo a d` such that `𝟙_[b, c] ≤ ψ ≤ 𝟙_(a, d)`. In particular,
`∫ ψ ∈ [c - b, d - a]`. -/
theorem Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo {a b c d : ℝ} (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo a d ∧
      (Icc b c).indicator 1 ≤ ψ ∧ ψ ≤ (Ioo a d).indicator 1 ∧
      ∫ x, ψ x ∈ Icc (c - b) (d - a) := by
  let ψ : ContDiffBump ((b + c) / 2) :=
    ⟨(c - b) / 2 + min (b - a) (d - c) / 3, (c - b) / 2 + 2 * min (b - a) (d - c) / 3,
      by grind, by grind⟩
  have hts : tsupport ψ ⊆ Ioo a d := by
    grind [ψ.tsupport_eq, Real.closedBall_eq_Icc]
  have hle : (Icc b c).indicator 1 ≤ ψ := fun x ↦ by
    by_cases hx : x ∈ Icc b c
    · rw [indicator_of_mem hx, Pi.one_apply, ψ.one_of_mem_closedBall ?h]
      case h => grind [Real.closedBall_eq_Icc]
    · simpa [indicator_of_notMem hx] using ψ.nonneg
  have hle' : ⇑ψ ≤ (Ioo a d).indicator 1 := fun x ↦ by
    by_cases hx : x ∈ Ioo a d
    · rw [indicator_of_mem hx, Pi.one_apply]
      exact ψ.le_one
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts h)]
  have hint : Integrable ψ := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have hind {s : Set ℝ} (hs : MeasurableSet s) (hs' : volume s ≠ ⊤) :
      Integrable (s.indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff hs).2 (integrableOn_const hs' (by simp))
  refine ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hts, hle, hle', ?_, ?_⟩
  · rw [← volume_real_Icc_of_le hbc, ← integral_indicator_one measurableSet_Icc]
    exact integral_mono (hind measurableSet_Icc (by simp)) hint hle
  · rw [← volume_real_Ioo_of_le (by linarith), ← integral_indicator_one measurableSet_Ioo]
    exact integral_mono hint (hind measurableSet_Ioo (by simp)) hle'

end Cutoff

/-! ### From `Mathlib/Analysis/SpecialFunctions/Pow/Continuity.lean`

`continuous_const_cpow'` is copied. Mathlib master also tags `continuousAt_const_cpow'` with
`@[fun_prop]`; only that attribute is added here. -/

section CpowLimits
open Real NNReal ENNReal Filter Set Complex
open scoped Topology

@[fun_prop]
theorem continuous_const_cpow' {a : ℂ} (ha : a ≠ 0) : Continuous (fun x : ℂ => a ^ x) := by
  rw [continuous_iff_continuousAt]
  intro b; exact continuousAt_const_cpow ha

attribute [fun_prop] continuousAt_const_cpow'

end CpowLimits

/-! ### From `Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean` -/

namespace SchwartzMap
variable {𝕜 E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
variable (𝕜)

@[fun_prop]
theorem continuous_seminorm (k n : ℕ) : Continuous (SchwartzMap.seminorm 𝕜 k n : 𝓢(E, F) → ℝ) :=
  (schwartz_withSeminorms 𝕜 E F).continuous_seminorm (k, n)

end SchwartzMap
