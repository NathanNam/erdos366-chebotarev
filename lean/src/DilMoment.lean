import DilMomentParts

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

open scoped ComplexConjugate


theorem principal_osc (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    {v : ℝ} (hv : 1 ≤ v) :
    pulseShift (1 : DirichletCharacter ℂ M) d v = (meanOsc d v:ℂ) := by
  rw [pulseShift,coeff_principal hm,Complex.conj_ofReal,avg_minus,avg_flat hm,meanOsc_eq hl d hv]

theorem principal_int (hm : M.Prime) (hl : 2 < M) (d : Pulse M) {R : ℝ} (hr : 192 ≤ R) :
    (∫ u in Set.Ioc (1:ℝ) R, pulseShift (1 : DirichletCharacter ℂ M) d u * (u:ℂ)⁻¹) =
      ((tableB M (pulseTable d R) - Real.log R / 2:ℝ):ℂ) := by
  rw [pulse_B_eq hl d hr,intervalIntegral.integral_of_le (by linarith : 1 ≤ R),
    ← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  dsimp only
  rw [principal_osc hm hl d hu.1.le,one_div,Complex.ofReal_mul,Complex.ofReal_inv,mul_comm]

theorem moment_upper_eq {p : ℝ → ℂ} {C : ℝ} (hp : GoodShift p C) {v : ℝ} (hv : 1 ≤ v) :
    upperPrim p v = ∫ u in (1:ℝ)..v, p u := by
  rw [upperPrim,min_eq_right hv,Complex.ofReal_one,one_mul,prim,prim,
    ← intervalIntegral.integral_add_adjacent_intervals (hp.int 0 1 le_rfl zero_le_one)
      (hp.int 1 v zero_le_one (zero_le_one.trans hv)),add_sub_cancel_left]

theorem moment_edge {p : ℝ → ℂ} {C : ℝ} (hp : GoodShift p C) :
    Tendsto (fun R : ℝ => (∫ u in (1:ℝ)..R, p u) * (R:ℂ)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    ?_ ((tendsto_const_nhds (x:=2*C)).div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  have h := (hp.bound R (zero_le_one.trans hR))
  have h' := hp.bound 1 zero_le_one
  simp only [min_eq_right hR,min_self,mul_one] at h h'
  rw [← moment_upper_eq hp hR,norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans hR),← div_eq_mul_inv,upperPrim,min_eq_right hR,
    Complex.ofReal_one,one_mul]
  apply div_le_div_of_nonneg_right _ (zero_le_one.trans hR)
  exact (norm_sub_le _ _).trans (by linarith)

theorem upper_moment [NeZero M] (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (hi : MellinConvergent (upperPrim (pulseShift (1 : DirichletCharacter ℂ M) d)) (-1))
    (hz : ∀ x : ℝ, 0 < x → x < 1 →
      upperPrim (pulseShift (1 : DirichletCharacter ℂ M) d) x = 0) :
    mellin (upperPrim (pulseShift (1 : DirichletCharacter ℂ M) d)) (-1) = (pulseB d:ℂ) := by
  let p := pulseShift (1 : DirichletCharacter ℂ M) d
  obtain ⟨C,hp⟩ := pulse_good hm hl (1 : DirichletCharacter ℂ M) d
  let F := fun v : ℝ => (v:ℂ)^((-1:ℂ)-1) • upperPrim p v
  have he : mellin (upperPrim p) (-1) = ∫ v in Set.Ioi 1, F v := by
    rw [← integral_Ici_eq_integral_Ioi]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ hv => zero_lt_one.trans_le hv)
    intro v hv
    exact (congrArg (_ • ·) (hz v hv.1 (lt_of_not_ge hv.2))).trans (smul_zero _)
  have hj : IntegrableOn F (Set.Ioi 1) :=
    (show IntegrableOn F (Set.Ioi 0) volume from hi).mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have h := intervalIntegral_tendsto_integral_Ioi 1 hj (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have ht := (tendsto_nhds_limUnder (pulse_B_limit hl d)).ofReal.sub (moment_edge hp)
  rw [sub_zero] at ht
  refine he.trans (tendsto_nhds_unique h (ht.congr' ?_))
  filter_upwards [eventually_ge_atTop (192:ℝ)] with R hR
  have h1 : 1 ≤ R := by linarith
  simp only [id_eq]
  rw [← principal_int hm hl d hR,← moment_parts p h1
    (hp.int 1 R zero_le_one (zero_le_one.trans h1)),intervalIntegral.integral_of_le h1]
  exact setIntegral_congr_fun measurableSet_Ioc (fun v hv =>
    congrArg ((v:ℂ)^((-1:ℂ)-1) • ·) (moment_upper_eq hp hv.1.le).symm)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms principal_osc
#print axioms principal_int
#print axioms moment_upper_eq
#print axioms moment_edge
#print axioms upper_moment
