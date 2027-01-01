import TailEnd

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

/-- Character transform of any finite table on a positive mesh. -/
theorem table_mellin {D : Mesh} {X : Profile ℕ} (χ : DirichletCharacter ℂ M)
    (hg : TableStep M D X) {z : ℂ} (hz : z ≠ 0) :
    HasMellin (fun v => coeff χ (tableSample X v)) (-z)
      (∑ i ∈ range D.N,
        (((D.z i:ℂ)^(-z) - (D.z (i+1):ℂ)^(-z))/z) * coeff χ (tableSample X (D.z i))) := by
  let f := fun v : ℝ => (v:ℂ)^(-z-1) * coeff χ (tableSample X v)
  have hm (i : ℕ) (hi : i < D.N) : D.z i < D.z (i+1) :=
    D.increasing (show i ≤ D.N from hi.le) (show i+1 ≤ D.N from hi) (Nat.lt_succ_self i)
  have hp (i : ℕ) (hi : i < D.N) : (0:ℝ) ∉ Set.uIcc (D.z i) (D.z (i+1)) := by
    have h : 0 < D.z i := D.positive.trans_le
      (D.increasing.monotoneOn (Nat.zero_le _) hi.le (Nat.zero_le _))
    exact Set.notMem_uIcc_of_lt h (h.trans (hm i hi))
  have hc (i : ℕ) (hi : i < D.N) :
      Set.EqOn f (fun v => (v:ℂ)^(-z-1) * coeff χ (tableSample X (D.z i)))
        (Set.Ico (D.z i) (D.z (i+1))) := by
    intro v hv
    refine congrArg ((v:ℂ)^(-z-1) * ·) ?_
    unfold coeff
    congr 1
    apply sum_congr rfl
    intro b hb
    have he : X b v = X b (D.z i) := (hg b hb).on_cell () i hi v hv
    simp only [tableSample,he]
  have hi (i : ℕ) (h : i < D.N) : IntervalIntegrable f volume (D.z i) (D.z (i+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (hm i h).le,
      integrableOn_congr_fun (hc i h) measurableSet_Ico,
      ← intervalIntegrable_iff_integrableOn_Ico_of_le (hm i h).le]
    exact (intervalIntegral.intervalIntegrable_cpow (.inr (hp i h))).mul_const _
  have ho (v : ℝ) (hv : 0 < v) (hs : v ∉ Set.Ico (D.z 0) (D.z D.N)) : f v = 0 := by
    have he (b : ℕ) (hb : b ∈ Ico 1 M) : χ (b : ZMod M) * (tableSample X v b:ℂ) = 0 := by
      have hx : X b v = 0 := (hg b hb).off_grid () v hv hs
      simp [tableSample,hx]
    unfold f
    rw [coeff,sum_eq_zero he,zero_div,mul_zero]
  have h0 := D.increasing.monotoneOn (show 0 ≤ D.N from Nat.zero_le _)
    (show D.N ≤ D.N from le_rfl) (Nat.zero_le _)
  constructor
  · have h := (intervalIntegrable_iff_integrableOn_Ico_of_le h0).mp
      (IntervalIntegrable.trans_iterate hi)
    refine (h.integrable_indicator measurableSet_Ico).integrableOn.congr_fun ?_ measurableSet_Ioi
    intro v hv
    change _ = f v
    by_cases he : v ∈ Set.Ico (D.z 0) (D.z D.N)
    · exact Set.indicator_of_mem he _
    · rw [Set.indicator_of_notMem he,ho v hv he]
  · have he : (∫ v in Set.Ioi 0, f v) = ∫ v in Set.Ico (D.z 0) (D.z D.N), f v := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      · exact fun _ hv => D.positive.trans_le hv.1
      exact fun v hv => ho v hv.1 hv.2
    change (∫ v in Set.Ioi 0, f v) = _
    rw [he,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le h0,
      ← intervalIntegral.sum_integral_adjacent_intervals hi]
    apply sum_congr rfl
    intro i hi'
    have hw := mem_range.mp hi'
    have hn : -z-1 ≠ -1 := by
      intro e
      apply hz
      linear_combination -e
    rw [intervalIntegral.integral_of_le (hm i hw).le,← integral_Ico_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Ico (hc i hw),integral_mul_const,
      integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le (hm i hw).le,
      integral_cpow (.inr ⟨hn,hp i hw⟩),sub_add_cancel,div_neg,← neg_div,neg_sub]

theorem test_mellin_decay (χ : DirichletCharacter ℂ M) {s : ℕ → ℝ → Prop}
    (hg : TableStep M grid (tableBit s)) :
    ∃ C : ℝ, ∀ z : ℂ, 1/2 ≤ z.re → 1 ≤ |z.im| →
      ‖mellin (fun v => coeff χ (tableSample (tableBit s) v)) (-z)‖ ≤ C / |z.im| := by
  refine ⟨∑ i ∈ range grid.N, 2 * ‖coeff χ (tableSample (tableBit s) (grid.z i))‖,?_⟩
  intro z hz ht
  have ht' := zero_lt_one.trans_le ht
  have hn := ht'.trans_le (Complex.abs_im_le_norm z)
  have hp (i : ℕ) : ‖(grid.z i:ℂ)^(-z)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (grid_pos i),Complex.neg_re]
    apply Real.rpow_le_one_of_one_le_of_nonpos _ (by linarith)
    simp [grid]
    positivity
  rw [(table_mellin χ hg (norm_pos_iff.mp hn)).2,sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,norm_div,mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hb := (norm_sub_le ((grid.z i:ℂ)^(-z)) ((grid.z (i+1):ℂ)^(-z))).trans
    (add_le_add (hp i) (hp (i+1)))
  exact div_le_div₀ (by norm_num) (by simpa only [one_add_one_eq_two] using hb)
    ht' (Complex.abs_im_le_norm z)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms table_mellin
#print axioms test_mellin_decay
