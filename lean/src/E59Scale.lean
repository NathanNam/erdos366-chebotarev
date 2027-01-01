import E59Budget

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


theorem raised_mean (i : K →+* Qbar) (H : Family ν Qbar) (J : Family (Option ν) Qbar)
    (L : Layout Plane X) (T : X → MvPolynomial ν K) (w : ν → ℝ)
    (p : InfinitePlace K → Present K X ν) (t δ : ℝ) (B : InfinitePlace K → ℝ) :
    mean (costs i H J L T w (fun v => raised (p v) (δ * B v)) t) =
    mean (costs i H J L T w p t) + t * δ * mean B := by
  unfold LocalCost.mean
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have he : costs i H J L T w (fun u => raised (p u) (δ * B u)) t v =
      costs i H J L T w p t v + t * (δ * B v) := by
    simp only [costs,Other.amount,raised]
    rw [mul_add,add_right_comm]
    rfl
  rw [he]
  ring

omit [Fintype X] in
theorem nonneg_charge (p : InfinitePlace K → Present K X ν)
    (I : Finset (FinPlace ℚ)) (V : ∀ u : FinPlace ℚ, Finset (PPlace K u.resPrime.val)) :
    0 ≤ selectedMass I V + mean (mass p) := by
  refine add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun z _ =>
    z.val.place.weight_pos.le) ?_
  exact Finset.sum_nonneg fun v _ => mul_nonneg (Place.inf v).weight_pos.le
    (Finset.sum_nonneg fun j _ => (p v).nonneg j)

/-- Uniform torus budgets at finite rear scale. The displayed counting
inequality is still needed for the selected class. -/
theorem at_scale [Nonempty D] {ht : 0 < t} (hfix : Fixed H J ρ ht R)
    (i : K →+* Qbar) (hf : L.At a f) (hn : T ≠ 0)
    (hint : ∀ x d, IsIntegral ℤ ((T x).coeff d)) (w : ν → ℝ)
    (hs : s.Nonempty) (hL : L.supp ⊆ s) {r : ℝ} (hr : 0 < r) :
    ∃ (k : ℕ) (h : D → Fin (k+1)), 0 < k ∧ err s (Fintype.card D) k ≤ 1/r ∧
      Best i H L T w f k h (err s (Fintype.card D) k) ∧
    ∀ C : ℝ, r * (Real.log (Fintype.card D) - Real.log (wordsOf h).card / k) ≤
      2*C + 1/r →
    ∀ (p : InfinitePlace K → Present K X ν) (B : InfinitePlace K → ℝ),
      (∀ v, atOne (p v).S = T) → (∀ v, UniformFibers f t v (p v) (B v)) →
    ∀ (I : Finset (FinPlace ℚ)) (V : ∀ u : FinPlace ℚ, Finset (PPlace K u.resPrime.val)),
    wanted i ρ ht (polyLoss H R L (MvPolynomial.map i ∘ T) w) I V ≤
      mean (costs i H J L T w p t) + t * spread C r * mean B +
        1/r * (selectedMass I V + mean (mass p)) := by
  obtain ⟨k,hk,he⟩ := power_at s (Fintype.card D) hr
  obtain ⟨h,hb,hx⟩ := hfix i L T w f a hf hn hint s hs hL k hk
  refine ⟨k,h,hk,he,hb,?_⟩
  intro C hc p B hS hu I V
  have hy := hx (fun v => raised (p v) (spread C r * B v)) hS
    (fun v => to_empirical hk hb.2.1 hr hc (hu v)) I V
  rw [raised_mean] at hy
  exact hy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (nonneg_charge p I V)))


end
end Erdos366.Empirical
