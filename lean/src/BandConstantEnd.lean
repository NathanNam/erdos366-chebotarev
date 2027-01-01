import BandConstantStirling
import BandConstantSplit
import BandSqueeze
open Filter MeasureTheory Chebyshev Finset
open scoped Topology Interval ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Global366.PulsePNT

theorem scalar_aux (hp : PNT) (K : ℕ) (hk : 0 < K) :
    ∃ F G : ℕ → ℝ, Tendsto F atTop (𝓝 (Real.log K - (_root_.harmonic K:ℝ))) ∧
    Tendsto G atTop (𝓝 ((K:ℝ)⁻¹)) ∧
    ∀ᶠ n : ℕ in atTop, |harmonic n - Real.log n - F n| ≤ G n := by
  have ht : Tendsto (fun n : ℕ => n*K) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hk) tendsto_id
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := stirling_log_limit.comp ht
  have hr := (firstRows_limit hp K).comp ht
  have hc := hp.comp hn
  have hf := (((hs.add_const (Real.log K)).add hc).sub hr)
  have hg := hc.div_const (K:ℝ)
  rw [show -(1:ℝ) + Real.log K + 1 = Real.log K by ring] at hf
  rw [one_div] at hg
  refine ⟨_,_,hf,hg,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n h
  have hpos : 0 < ((n*K:ℕ):ℝ) := by positivity
  have hx := div_le_div_of_nonneg_right (row_error n K hk) hpos.le

  have h₁ : (n:ℝ) ≠ 0 := by positivity
  have h₂ : (K:ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  convert hx using 1
  · rw [← show |((n*K:ℕ):ℝ)| = ((n*K:ℕ):ℝ) from abs_of_pos hpos, ← abs_div]
    simp only [Nat.cast_mul, Real.log_mul h₁ h₂,
      abs_of_pos (show 0 < (n:ℝ)*K by positivity)]
    congr 1
    field_simp
    ring
  · rw [Nat.cast_mul]
    field_simp

theorem scalar_of_pnt (hp : PNT) : ScalarInput :=
  scalar_squeeze (scalar_aux hp)

end Global366.PulsePNT
end
open Global366.PulsePNT
#print axioms scalar_aux
#print axioms scalar_of_pnt
