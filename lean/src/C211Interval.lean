import C211Rule

namespace Erdos366.Prices.Cut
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

variable {K A X ν I : Type} [Field K] [Field A]
variable {G : Functional circleWidth (trivAV A)} {L : Layout Plane X}
variable {H : Family ν A} {J : Family (Option ν) A}
variable {n D : ℕ} {d : ν →₀ ℕ} {w : ν → ℝ} {s : Finset Plane}
variable {t C δ M : ℝ} {c : I → ℝ} {u : I → Option ν → ℝ}

theorem monotone_test (hn : 0 < n) (d : ν →₀ ℕ) {b a : ℕ} {r : Option ν → ℝ}
    (hr : 0 ≤ (b : ℝ) * r none - a * r none) :
    wt (extend d a) r / n ≤ wt (extend d b) r / n := by
  rw [wt_extend,wt_extend]
  exact div_le_div_of_nonneg_right (add_le_add_left (sub_nonneg.mp hr) _) (Nat.cast_pos.mpr hn).le

theorem interval (hn : 0 < n) {a b k : ℕ} (ha : keep d n C δ c u a)
    (hb : keep d n C δ c u b) (hak : a ≤ k) (hkb : k ≤ b) : keep d n C δ c u k := by
  intro j
  rcases le_total 0 (u j none) with h | h
  · exact (ha j).trans_le (add_le_add_right (monotone_test hn d (sub_nonneg.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hak) h))) _)
  · exact (hb j).trans_le (add_le_add_right (monotone_test hn d (sub_nonneg.mpr
      (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hkb) h))) _)

theorem upper_tail (hn : 0 < n) (hu : ∀ j, u j none ≤ 0)
    {a b : ℕ} (ha : a ∈ removed d n D C δ c u) (hab : a ≤ b) (hb : b ≤ n * D) :
    b ∈ removed d n D C δ c u := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hb),fun h =>
    (Finset.mem_filter.mp ha).2 (fun j => ?_)⟩
  exact (h j).trans_le (add_le_add_right (monotone_test hn d (sub_nonneg.mpr
    (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hab) (hu j)))) _)


end
end Erdos366.Prices.Cut
