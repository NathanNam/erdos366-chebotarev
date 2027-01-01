import E59Realize

namespace Erdos366.Empirical
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Erdos366.Prices.Torus
open Erdos366.Prices.Cut Erdos366.Prices.Approx NumberField
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Erdos366.Prices.Other
open Erdos366.Prices.LocalCost
open Erdos366.Prices

local notation "Qbar" => AlgebraicClosure ℚ
variable {K X D ν : Type} [Field K] 
variable {k : ℕ} {f : X → D} {a : Plane} {L : Layout Plane X} {s : Finset Plane}
variable {T : X → MvPolynomial ν K} {h : D → Fin (k+1)}
variable [Fintype X] {i : K →+* Qbar} {H : Family ν Qbar} {J : Family (Option ν) Qbar}
variable {w : ν → ℝ} {e t : ℝ}
variable [Fintype D] [NumberField K] {p : InfinitePlace K → Present K X ν}
variable {G : Functional circleWidth (trivAV Qbar)} {ρ : PairLaws Qbar}
variable {R : ∀ v : FinPlace ℚ, LocalPair Qbar v t → Family ν Qbar}


def spread (C r : ℝ) := 2 * Real.sqrt ((2*C + 1/r)/r)

theorem spread_limit (C : ℝ) : Tendsto (spread C) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => 2*C + 1/r) atTop (𝓝 (2*C)) := by
    simpa using (tendsto_const_nhds (x := 2*C)).add (tendsto_inv_atTop_zero (𝕜 := ℝ))
  unfold spread
  simpa using ((h.div_atTop tendsto_id).sqrt.const_mul (2 : ℝ))

theorem power_at (s : Finset Plane) (A : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ k : ℕ, 0 < k ∧ err s A k ≤ 1/r := by
  have h := (err_limit s A).eventually (gt_mem_nhds (show 0 < 1/r by positivity))
  obtain ⟨k,hk,he⟩ := ((eventually_gt_atTop (0:ℕ)).and h).exists
  exact ⟨k,hk,le_of_lt he⟩

def raised (p : Present K X ν) (z : ℝ) : Present K X ν := { p with M := p.M + z }

def UniformFibers (f : X → D) (t : ℝ) (v : InfinitePlace K)
    (p : Present K X ν) (B : ℝ) : Prop :=
  ∀ z : Option ν → ℂ, (∀ j, ‖z j‖ = Real.exp ((t⁻¹ • ∑ a, p.mass a • p.u a) j)) →
  ∃ b : D → ℝ, (∀ d, (∑ x ∈ Finset.univ.filter (fun x => f x = d),
    ‖MvPolynomial.eval₂ v.embedding z (p.S x)‖ ^ 2) ≤ Real.exp (2*b d)) ∧
    Real.log (Fintype.card D) / 2 + (∑ d, (Fintype.card D:ℝ)⁻¹ * b d) ≤ p.M ∧
    ∑ d, |b d| ≤ B

omit [NumberField K] in
theorem to_empirical [Nonempty D] {r C B : ℝ} {v : InfinitePlace K} {q : Present K X ν}
    (hk : 0 < k) (hh : (wordsOf h).Nonempty) (hr : 0 < r)
    (hc : r * (Real.log (Fintype.card D) - Real.log (wordsOf h).card / k) ≤
      2*C + 1/r)
    (hu : UniformFibers f t v q B) :
    fibers f k h t v (raised q (spread C r * B)) := by
  intro z hz
  obtain ⟨b,hb,hm,hB⟩ := hu z hz
  refine ⟨b,hb,?_⟩
  have hd : 0 ≤ spread C r := by unfold spread; positivity
  change _ ≤ q.M + spread C r * B
  refine le_trans ?_ (add_le_add hm (mul_le_mul_of_nonneg_left hB hd))
  rw [add_assoc,add_le_add_iff_left,← sub_le_iff_le_add',← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [← sub_mul]
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (frequency_bound hk hh hr hc d) (abs_nonneg _)


end
end Erdos366.Empirical
