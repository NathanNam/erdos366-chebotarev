import BS78Finish

namespace Erdos366.MomentLimit
open Real Filter NumberField Erdos366.MomentGate Erdos366.LogWindow
open scoped Classical nonZeroDivisors Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable (E : Type) [Field E] [NumberField E]

/-- Every term has weight at most the logarithmic cutoff. -/
theorem upper {t : ℝ} (ht : 0 < t) :
    logSum E (exp t) / exp t / t ≤ idealRatio E t := by
  rw [ratio_eq, div_le_iff₀ ht, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (exp_pos t)]
  unfold logSum countAt
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun I h => ?_
  apply (Real.log_le_iff_le_exp ?_).mpr ((mem_ideals E).mp h)
  exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I

/-- The ideals above exp(dt) each contribute at least dt. -/
theorem lower {t d : ℝ} (ht : 0 < t) (hd : d ≤ 1) :
    d * (idealRatio E t - countAt E (exp (d*t)) / exp t) ≤
      logSum E (exp t) / exp t / t := by
  have hs : ideals E (exp (d*t)) ⊆ ideals E (exp t) := by
    intro I hi
    exact (mem_ideals E).mpr (((mem_ideals E).mp hi).trans
      (Real.exp_le_exp.mpr (mul_le_of_le_one_left ht.le hd)))
  have lo : (∑ _I ∈ ideals E (exp t) \ ideals E (exp (d*t)), d*t) ≤
      logSum E (exp t) := by
    unfold logSum
    refine le_trans (b := ∑ I ∈ ideals E (exp t) \ ideals E (exp (d*t)),
      log (Ideal.absNorm (I : Ideal (𝓞 E)))) ?_ ?_
    · refine Finset.sum_le_sum fun I hi => ?_
      have h := (Finset.mem_sdiff.mp hi).2
      rw [mem_ideals] at h
      exact (Real.exp_le_exp.mp ((le_of_not_ge h).trans_eq
        (Real.exp_log (by exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I :
          (0 : ℝ) < Ideal.absNorm (I : Ideal (𝓞 E)))).symm))
    · refine Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun I _ _ => ?_
      exact Real.log_nonneg (by exact_mod_cast (Ideal.absNorm_pos_of_nonZeroDivisors I : 1 ≤ _))
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hs,
    Nat.cast_sub (Finset.card_le_card hs)] at lo
  rw [ratio_eq, le_div_iff₀ ht, le_div_iff₀ (exp_pos t)]
  unfold countAt
  convert lo using 1
  field_simp

/-- A cutoff at exp(dt), for any fixed 0 < d < 1, contributes a vanishing
fraction of exp(t). No quantitative remainder for the ideal count is used. -/
theorem small_count {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    Tendsto (fun t => countAt E (exp (d*t)) / exp t) atTop (𝓝 0) := by
  have a := (ideal_limit E).comp (tendsto_id.const_mul_atTop hd)
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hd'))
  have z := a.mul h
  rw [mul_zero] at z
  apply z.congr'
  filter_upwards with t
  change idealRatio E (d*t) * exp ((d-1)*t) = countAt E (exp (d*t)) / exp t
  rw [ratio_eq, sub_mul, one_mul, Real.exp_sub]
  field_simp

/-- The logarithmically weighted ideal count has the same limiting constant as
the ordinary ideal count after dividing by t at cutoff exp(t). -/
theorem log_limit :
    Tendsto (fun t => logSum E (exp t) / exp t / t)
      atTop (𝓝 (dedekindZeta_residue E)) := by
  have hc := dedekindZeta_residue_pos E
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro y hy
    obtain ⟨d,h,d1⟩ := exists_between (max_lt ((div_lt_one hc).mpr hy) zero_lt_one)
    have hd : 0 < d := (le_max_right _ _).trans_lt h
    have hdc : y < d * dedekindZeta_residue E :=
      (div_lt_iff₀ hc).mp ((le_max_left _ _).trans_lt h)
    have z := ((ideal_limit E).sub (small_count E hd d1)).const_mul d
    rw [sub_zero] at z
    filter_upwards [z.eventually (lt_mem_nhds hdc),eventually_gt_atTop (0:ℝ)] with t h₁ ht
    exact lt_of_lt_of_le h₁ (lower E ht d1.le)
  · intro y hy
    filter_upwards [(ideal_limit E).eventually (gt_mem_nhds hy),
      eventually_gt_atTop (0:ℝ)] with t h₁ ht
    exact (upper E ht).trans_lt h₁

/-- The whole prime-power convolution has a positive linear slope. This
sum still includes higher powers and higher residue degrees. -/
theorem power_limit :
    Tendsto (fun t => (∑ w ∈ powers E (exp t), weight E t w) / t)
      atTop (𝓝 (dedekindZeta_residue E)) := by
  simp_rw [← log_identity]
  exact log_limit E

/-- Uniform upper bound, including all negative log cutoffs and the
initial compact range where no asymptotic estimate is available. -/
theorem ratio_bounded :
    ∃ B : ℝ, 0 < B ∧ ∀ u, 0 ≤ idealRatio E u ∧ idealRatio E u ≤ B := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((ideal_limit E).eventually
    (gt_mem_nhds (lt_add_one (dedekindZeta_residue E))))
  have hc := dedekindZeta_residue_pos E
  let B := max (dedekindZeta_residue E+1) (countAt E (exp M))
  have pos : 0 < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨B,pos,fun u => ⟨?_,?_⟩⟩
  · rw [ratio_eq,countAt]
    positivity
  by_cases h : M ≤ u
  · exact (show idealRatio E u < dedekindZeta_residue E+1 from hM u h).le.trans
      (le_max_left _ _)
  rw [ratio_eq]
  by_cases h₁ : 1 ≤ exp u
  · have sub : ideals E (exp u) ⊆ ideals E (exp M) := fun _ hi =>
      (mem_ideals E).mpr (((mem_ideals E).mp hi).trans
        (Real.exp_le_exp.mpr (le_of_not_ge h)))
    refine (div_le_self ?_ h₁).trans (le_trans ?_ (le_max_right _ _))
    · unfold countAt
      positivity
    · unfold countAt
      exact_mod_cast Finset.card_le_card sub
  · have empty : ideals E (exp u) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro I hI
      exact h₁ (le_trans (by exact_mod_cast (Ideal.absNorm_pos_of_nonZeroDivisors I : 1 ≤ _)) ((mem_ideals E).mp hI))
    rw [countAt,empty,Finset.card_empty,Nat.cast_zero,zero_div]
    exact pos.le

end
end Erdos366.MomentLimit
#print axioms Erdos366.MomentLimit.upper
#print axioms Erdos366.MomentLimit.lower
#print axioms Erdos366.MomentLimit.small_count
#print axioms Erdos366.MomentLimit.log_limit
#print axioms Erdos366.MomentLimit.power_limit
#print axioms Erdos366.MomentLimit.ratio_bounded
