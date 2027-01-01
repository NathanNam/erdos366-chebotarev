import FitRounding

/-! Determinant part of the weighted-frame passage at H = log t. -/
namespace Erdos366.GraphFit
open Erdos366.DMap
open Global366 Global366.SlotEnergy Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange
open Global366.GainLink Global366.GainLink.Packet
open Global366.RealLocal Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith NumberField
open Profile366 Weighted93 Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 15000

open Erdos366.DMapCheck Filter
open scoped Topology ComplexConjugate

variable {F : Type} [Field F] [NumberField F]
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]

variable (d : Presentation x y P S L n) {A : Residual F n S} {g : ℕ → Padding d}

theorem log_scale (h : RealizesScale d A g) (j : P) :
    Tendsto (fun t : ℕ => RowSystem.avgLog ((g t).scale j) - Real.log t) atTop
      (𝓝 (B (counts d.marked j) / (Module.finrank ℚ F : ℝ) - Real.log d.Λ)) := by
  let c := rate d j
  have hc : 0 < c := rate_pos d j
  have L (τ : F →ₐ[ℚ] ℂ) :
      Tendsto (fun t : ℕ => Real.log ‖τ ((g t).scale j)‖ - Real.log t) atTop
        (𝓝 (Real.log c)) := by
    have q : Tendsto (fun t : ℕ => ‖(t:ℂ)⁻¹ * τ ((g t).scale j)‖) atTop (𝓝 c) := by
      simpa only [Complex.norm_real, Real.norm_eq_abs,abs_of_pos (rate_pos d j)]
        using (h.packet j τ).norm
    apply (q.log hc.ne').congr'
    filter_upwards [q.eventually_ne hc.ne', eventually_gt_atTop 0] with t ht hp
    rw [norm_mul, norm_inv, Complex.norm_natCast] at ht ⊢
    rw [Real.log_mul (left_ne_zero_of_mul ht) (right_ne_zero_of_mul ht),Real.log_inv]
    ring
  have he : (Module.finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have q := (tendsto_finsetSum univ (fun τ _ => L τ)).div_const (Module.finrank ℚ F : ℝ)
  simp only [sum_sub_distrib, sum_const, card_univ, AlgHom.card, nsmul_eq_mul,
    sub_div, mul_div_cancel_left₀ _ he] at q
  have hl : Real.log c = B (counts d.marked j) / (Module.finrank ℚ F : ℝ) - Real.log d.Λ := by
    unfold c rate
    rw [Real.log_div (Real.exp_pos _).ne' (zero_lt_one.trans_le d.bound.1).ne',Real.log_exp]
  rw [hl] at q
  exact q

def correction : ℝ :=
  ∑ j, B (counts d.marked j) * R (counts d.marked j) / (Module.finrank ℚ F : ℝ)

theorem det_limit (h : RealizesScale d A g) :
    Tendsto (fun t : ℕ => scaledDet d (g t) + Real.log t * massSum d) atTop
      (𝓝 (d.rows.logdet - correction d + Real.log d.Λ * massSum d)) := by
  have q := tendsto_finsetSum univ (fun j _ =>
    (log_scale d h j).const_mul (R (counts d.marked j)))
  have ex (t : ℕ) :
      (∑ i ∈ d.positiveMass, R (counts d.marked i) * RowSystem.avgLog ((g t).scale i)) =
      ∑ i, R (counts d.marked i) * RowSystem.avgLog ((g t).scale i) := by
    refine sum_subset (subset_univ _) ?_
    intro i hi ho
    have hz := le_of_not_gt (fun h => ho (mem_filter.mpr ⟨hi,h⟩))
    rw [le_antisymm hz (Component.Splice.Cross.nonneg_R _),zero_mul]
  have eq : (∑ j, R (counts d.marked j) * (B (counts d.marked j) /
        (Module.finrank ℚ F : ℝ) - Real.log d.Λ)) = correction d - Real.log d.Λ * massSum d := by
    unfold correction massSum
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [eq] at q
  rw [show d.rows.logdet - correction d + Real.log d.Λ * massSum d =
    d.rows.logdet - (correction d - Real.log d.Λ * massSum d) by ring]
  apply (tendsto_const_nhds.sub q).congr'
  filter_upwards with t
  unfold scaledDet massSum
  rw [ex]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  ring

end
end Erdos366.GraphFit

#print axioms Erdos366.GraphFit.log_scale
#print axioms Erdos366.GraphFit.det_limit
