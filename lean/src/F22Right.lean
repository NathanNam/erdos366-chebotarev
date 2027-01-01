import P13End

namespace Erdos366.Prices.Laws
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {A : Type} [Field A] [CharZero A] {v : FinPlace ℚ} {t : ℝ}
variable {G : Functional circleWidth (trivAV A)} {ρ : PairLaws A}

/-- A countable approach to zero used for measurability and integration. -/
def stepSize (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem step_pos (n : ℕ) : 0 < stepSize n := by
  unfold stepSize
  positivity

theorem step_anti : Antitone stepSize := by
  intro m n h
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)

theorem step_zero : Tendsto stepSize atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The countable supremum is the limit along the full positive half-line. -/
theorem right_rate {f : ℝ → ℝ} (h : AntitoneOn f (Set.Ioi 0)) :
    Tendsto (fun t => ENNReal.ofReal (f t)) (𝓝[>] (0 : ℝ))
      (𝓝 (⨆ n, ENNReal.ofReal (f (stepSize n)))) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨n,hn⟩ := lt_iSup_iff.mp ha
    filter_upwards [Ioo_mem_nhdsGT (step_pos n)] with t ht
    exact hn.trans_le (ENNReal.ofReal_le_ofReal (h ht.1 (step_pos n) ht.2.le))
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨n,hn⟩ := (step_zero.eventually (gt_mem_nhds (show 0 < t from ht))).exists
    exact lt_of_le_of_lt ((ENNReal.ofReal_le_ofReal (h (step_pos n) ht hn.le)).trans
      (le_iSup (fun k => ENNReal.ofReal (f (stepSize k))) n)) ha

theorem finite_right {f : ℝ → ℝ} {D : ℝ≥0∞}
    (hn : ∀ t, 0 < t → 0 ≤ f t)
    (h : Tendsto (fun t => ENNReal.ofReal (f t)) (𝓝[>] (0 : ℝ)) (𝓝 D))
    (hd : D < ⊤) : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 D.toReal) := by
  refine ((ENNReal.tendsto_toReal hd.ne).comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ENNReal.toReal_ofReal (hn t ht)

end
end Erdos366.Prices.Laws
