import E59Price
import E59Frequency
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


def err (s : Finset Plane) (r k : ℕ) : ℝ :=
  circleWidth s * r * (Real.log (k+1 : ℝ) / k)

theorem err_limit (s : Finset Plane) (r : ℕ) :
    Tendsto (err s r) atTop (𝓝 0) := by
  unfold err
  simpa only [mul_one,mul_zero] using
    (tendsto_log_linear 1 zero_le_one).const_mul (circleWidth s * r)

variable [Fintype D] [Nonempty D]

def Best (i : K →+* A) (H : Family ν A) (L : Layout Plane X)
    (T : X → MvPolynomial ν K) (w : ν → ℝ) (f : X → D) (k : ℕ)
    (h : D → Fin (k+1)) (e : ℝ) : Prop :=
  slice f k h T ≠ 0 ∧ (wordsOf h).Nonempty ∧
  (∀ g, slice f k g T ≠ 0 → value i H (L.pow k) (slice f k g T) w ≤
    value i H (L.pow k) (slice f k h T) w) ∧
  0 ≤ value i H L T w - value i H (L.pow k) (slice f k h T) w / k ∧
  value i H L T w - value i H (L.pow k) (slice f k h T) w / k ≤ e ∧
  ∀ d, ((h d).val / (k:ℝ) - (Fintype.card D:ℝ)⁻¹)^2/4 ≤
    Real.log (Fintype.card D) - Real.log (wordsOf h).card / k

/-- The type is chosen by the geometric price alone. Local prices, deformations
and states will use exactly this same type. -/
theorem choose_type (i : K →+* A) (H : Family ν A) (hf : L.At a f) (hn : T ≠ 0)
    (w : ν → ℝ) (hs : s.Nonempty) (hL : L.supp ⊆ s) (hk : 0 < k) :
    ∃ h, Best i H L T w f k h (err s (Fintype.card D) k) := by
  let U := liftPoly i T
  have hx : U ≠ 0 := mt (lifted_zero i T).mp hn
  have hu : tpow U k ≠ 0 := by
    obtain ⟨x,hx'⟩ := Function.ne_iff.mp hx
    change U x ≠ 0 at hx'
    exact Function.ne_iff.mpr ⟨fun _ => x,by simp [hx']⟩
  have he := slice_sum f k U
  obtain ⟨g,hg,hb⟩ := (H.price w).exists_term_real hs ((L.supp_pow k).trans hL)
    (T := fun j => slice f k j U) (by rw [he]; exact hu)
  rw [he,real_tpow _ _ hx,← circleWidth_eq_flat,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Real.log_pow] at hb
  have hg' : slice f k g T ≠ 0 := by
    intro ht
    apply hg
    rw [show U = liftPoly i T from rfl,← lift_slice]
    exact (lifted_zero i _).mpr ht
  let A₀ := Finset.univ.filter fun j => slice f k j T ≠ 0
  have ha : g ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg'⟩
  obtain ⟨h,hm,hmx⟩ := Finset.exists_max_image A₀
    (fun j => value i H (L.pow k) (slice f k j T) w) ⟨g,ha⟩
  have hh := (Finset.mem_filter.mp hm).2
  have hw := slice_words hh
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  refine ⟨h,hh,hw,fun j hj => hmx j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩),
    sub_nonneg.mpr ((div_le_iff₀' hk').mpr (slice_le hf hn hh i H w)),?_,frequency hk hw⟩
  have hb' : k * value i H L T w ≤ value i H (L.pow k) (slice f k g T) w +
      circleWidth s * (Fintype.card D * Real.log (k+1:ℝ)) := by
    rw [show U = liftPoly i T from rfl,← lift_slice] at hb
    exact hb
  unfold err
  rw [← mul_div_assoc,sub_le_iff_le_add,← add_div,le_div_iff₀ hk']
  linarith only [hb',hmx g ha]

end
end Erdos366.Empirical
