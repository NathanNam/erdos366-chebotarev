import E59Present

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

variable {K A X D ν : Type} [Field K] [Field A]
variable {k : ℕ} {f : X → D} {a : Plane} {L : Layout Plane X} {s : Finset Plane}
variable {T : X → MvPolynomial ν K} {h : D → Fin (k+1)}
variable [Fintype X] {i : K →+* A} {H : Family ν A} {J : Family (Option ν) A}
variable {w : ν → ℝ} {e t : ℝ}
variable [Fintype D]
variable {p : Present K X ν}

omit [Fintype D] in
theorem state_le (hf : L.At a f) (hn : T ≠ 0) (hz : slice f k h T ≠ 0)
    (hS : atOne p.S = T) (i : K →+* A) (H : Family ν A)
    (J : Family (Option ν) A) (w : ν → ℝ) (j : p.idx) :
    prices H J (L.pow k) (MvPolynomial.map i ∘ slice f k h T)
      (MvPolynomial.map i ∘ slice f k h p.S) w p.formal p.u j ≤
      k * prices H J L (MvPolynomial.map i ∘ T) (MvPolynomial.map i ∘ p.S) w
        p.formal p.u j := by
  unfold prices
  split
  · have h1 := atOne_ne (hS.symm ▸ hn : atOne p.S ≠ 0)
    have h2 : atOne (slice f k h p.S) ≠ 0 := by rw [slice_atOne,hS]; exact hz
    exact slice_le hf h1 (atOne_ne h2) i J _
  exact slice_le hf hn hz i H _

theorem amount_le (hf : L.At a f) (hk : 0 < k) (hn : T ≠ 0)
    (hb : Best i H L T w f k h e)
    (hS : atOne p.S = T) (J : Family (Option ν) A) (t : ℝ) :
    Other.amount i H J (L.pow k) (slice f k h T) w (powered f k h p) t ≤
      k * (Other.amount i H J L T w p t + (∑ j, p.mass j) * e) := by
  have H₀ := hb.2.2.2.2.1
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have ht := (le_div_iff₀' hk').mp ((sub_le_comm).mp H₀)
  unfold value at ht
  simp only [Other.amount, powered]
  rw [add_assoc, mul_add, mul_left_comm _ t, Finset.sum_mul, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_add, mul_left_comm (k:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (p.nonneg j)
  linarith only [state_le hf hn hb.1 hS i H J w j, ht]

theorem loss_le (hf : L.At a f) (hk : 0 < k) (hn : T ≠ 0)
    (hb : Best i H L T w f k h e)
    (B : Family ν A) :
    value i H L T w - value i B L T w ≤
      (value i H (L.pow k) (slice f k h T) w - value i B (L.pow k) (slice f k h T) w) / k + e := by
  have hx := (div_le_iff₀' (show (0:ℝ) < k by exact_mod_cast hk)).mpr
    (slice_le hf hn hb.1 i B w)
  rw [sub_div]
  linarith only [hb.2.2.2.2.1,hx]

end
end Erdos366.Empirical
