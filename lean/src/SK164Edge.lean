import SK164Decay
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.Interval.Set.OrdConnectedLinear
import Mathlib.Tactic.Linarith

namespace Erdos366.Skeleton.Neutral
open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

private theorem old_edges_inside {J : Set ℝ} (hne : J.Nonempty) (hc : J.OrdConnected) :
    Set.Ioo (sInf J) (sSup J) ⊆ J := by
  intro t ht
  obtain ⟨a,ha,hat⟩ := exists_lt_of_csInf_lt hne ht.1
  obtain ⟨b,hb,htb⟩ := exists_lt_of_lt_csSup hne ht.2
  exact hc.out ha hb ⟨hat.le, htb.le⟩

/-- Ignoring endpoints is legitimate for the integral, including on a singleton. -/
private theorem old_edges_integral {J : Set ℝ} (hne : J.Nonempty) (hc : J.OrdConnected)
    (hl : BddBelow J) (hu : BddAbove J) (hx : 2 ≤ sInf J) :
    (∫ t in J, (1:ℝ)/t) = Real.log (sSup J / sInf J) := by
  have hxy := csInf_le_csSup hne hl hu
  have hx0 : 0 < sInf J := by linarith
  have he : Set.Ioo (sInf J) (sSup J) =ᵐ[volume] Set.Icc (sInf J) (sSup J) :=
    Ioo_ae_eq_Icc
  rw [← integral_one_div_of_pos hx0 (hx0.trans_le hxy), intervalIntegral.integral_of_le hxy]
  apply setIntegral_congr_set
  filter_upwards [he] with t ht
  change (t ∈ Set.Ioo (sInf J) (sSup J)) = (t ∈ Set.Icc (sInf J) (sSup J)) at ht
  apply propext
  constructor
  · intro h
    have hi := ht.mpr (subset_Icc_csInf_csSup hl hu h)
    exact ⟨hi.1, hi.2.le⟩
  · intro h
    exact old_edges_inside hne hc (ht.mpr ⟨h.1.le,h.2⟩)

/-- The discrete sums can differ at each endpoint once at most. -/
private theorem old_edges_sum {J : Set ℝ} (hne : J.Nonempty) (hc : J.OrdConnected)
    (hl : BddBelow J) (hu : BddAbove J) (hx : 2 ≤ sInf J) (f : ℕ → ℝ)
    {D : ℝ} (hd : 0 ≤ D) (hf : ∀ n : ℕ, sInf J ≤ (n:ℝ) → |f n| ≤ D) :
    |(∑ n ∈ range (⌊sSup J⌋₊+1) with (Nat.cast n : ℝ) ∈ J, f n) -
      ∑ n ∈ Ioc ⌊sInf J⌋₊ ⌊sSup J⌋₊, f n| ≤ D+D := by
  let x := sInf J
  let y := sSup J
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hy0 : 0 ≤ y := hx0.trans (csInf_le_csSup hne hl hu)
  let N := range (⌊y⌋₊+1)
  have hN (n : ℕ) : n ∈ N ↔ (n:ℝ) ≤ y := by
    rw [show N = range (⌊y⌋₊+1) from rfl, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hy0]
  have hEq : Ioc ⌊sInf J⌋₊ ⌊sSup J⌋₊ = N.filter (fun n : ℕ => x < (n:ℝ)) := by
    ext n
    rw [mem_Ioc, mem_filter, hN, Nat.floor_lt hx0, Nat.le_floor_iff hy0, and_comm]
  let m (k n : ℕ) : ℝ := if n = k then D else 0
  have hm (k n : ℕ) : 0 ≤ m k n := by unfold m; split <;> simp [hd]
  have hm' (k : ℕ) : ∑ n ∈ N, m k n ≤ D := by
    simp only [m,sum_ite_eq']
    split <;> simp [hd]
  rw [hEq, sum_filter, sum_filter, ← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine le_trans (b := ∑ n ∈ N, m ⌊x⌋₊ n + ∑ n ∈ N, m ⌊y⌋₊ n) ?_
    (add_le_add (hm' _) (hm' _))
  rw [← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  by_cases hJ : (n:ℝ) ∈ J
  · have hxn : x ≤ (n:ℝ) := csInf_le hl hJ
    rw [ite_eq_left hJ]
    rcases hxn.eq_or_lt with hh | hh
    · have hk : n = ⌊x⌋₊ := by rw [hh, Nat.floor_natCast]
      rw [ite_eq_right (not_lt_of_ge hh.ge), sub_zero]
      exact (hf n hxn).trans (le_add_of_le_of_nonneg
        (show D ≤ m ⌊x⌋₊ n by simp [m,hk]) (hm _ _))
    · rw [ite_eq_left hh,sub_self,abs_zero]
      exact add_nonneg (hm _ _) (hm _ _)
  · rw [ite_eq_right hJ]
    by_cases hxn : x < (n:ℝ)
    · have hny : (n:ℝ) = y := ((hN n).mp hn).eq_or_lt.resolve_right fun h =>
        hJ (old_edges_inside hne hc ⟨hxn,h⟩)
      have hk : n = ⌊y⌋₊ := by rw [← hny, Nat.floor_natCast]
      rw [ite_eq_left hxn, zero_sub, abs_neg]
      exact (hf n hxn.le).trans (le_add_of_nonneg_of_le (hm _ _)
        (show D ≤ m ⌊y⌋₊ n by simp [m,hk]))
    · rw [ite_eq_right hxn,sub_self,abs_zero]
      exact add_nonneg (hm _ _) (hm _ _)

/-- Extend the two-sided estimate over (x,y] to every nonempty bounded
interval, preserving the exponent. Its endpoint losses depend only on
the lower endpoint. -/
theorem old_edges_exp (a : ℕ → ℝ) (d c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (ha : ∀ n : ℕ, 2 ≤ n → |a n| ≤ Real.log n)
    (h : ∀ x y : ℝ, 2 ≤ x → x ≤ y →
      |(∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (n:ℝ)⁻¹ * a n) - d * Real.log (y/x)| ≤
        C * Real.exp (-c * Real.sqrt (Real.log x))) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ J : Set ℝ, J.Nonempty → Set.OrdConnected J →
      BddBelow J → BddAbove J → 2 ≤ sInf J →
      |(∑ n ∈ Finset.range (⌊sSup J⌋₊+1) with (Nat.cast n : ℝ) ∈ J, (n:ℝ)⁻¹ * a n) -
        d * (∫ t in J, (1:ℝ)/t)| ≤ B * Real.exp (-b * Real.sqrt (Real.log (sInf J))) := by
  obtain ⟨D,hD,hdec⟩ := old_endpoint_decay c hc
  refine ⟨c,D+D+C,hc,by positivity,?_⟩
  intro J hne hj hl hu hx
  let f := fun n : ℕ => (n:ℝ)⁻¹ * a n
  have hbound (n : ℕ) (hn : sInf J ≤ (n:ℝ)) :
      |f n| ≤ D * Real.exp (-c * Real.sqrt (Real.log (sInf J))) := by
    have hn2 : 2 ≤ n := by exact_mod_cast hx.trans hn
    dsimp only [f]
    rw [inv_mul_eq_div, abs_div, show |(n:ℝ)| = (n:ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
    exact (div_le_div_of_nonneg_right (ha n hn2) (Nat.cast_nonneg n)).trans (hdec _ _ hx hn)
  have hsum := old_edges_sum hne hj hl hu hx f (mul_nonneg hD.le (Real.exp_pos _).le) hbound
  have hmain := h _ _ hx (csInf_le_csSup hne hl hu)
  rw [old_edges_integral hne hj hl hu hx, add_mul, add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add hsum hmain)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_edges_exp
