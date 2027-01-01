import DilUpperDef

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open scoped ComplexConjugate
open Asymptotics
variable {M : ℕ} {p : ℝ → ℂ} {C : ℝ} {z : ℂ}

theorem upper_zero (hl : 2 < M) (χ : DirichletCharacter ℂ M) (d : Pulse M)
    (x : ℝ) (h : 0 < x) (hx : x < 1) : upperPrim (pulseShift χ d) x = 0 := by
  have he (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) :
      prim (pulseShift χ d) y = conj (coeff χ (fun _ => -y/2)) := by
    rw [(pulse_integral hl χ d hy).2]
    simp_rw [(label_below d _ hy hy').2]
  rw [upperPrim,he x h.le hx.le,he 1 zero_le_one le_rfl,min_eq_left hx.le,sub_eq_zero]
  unfold coeff
  rw [map_div₀,map_div₀,← mul_div_assoc,map_sum,map_sum,mul_sum]
  congr 1
  apply sum_congr rfl
  intro b _
  simp only [map_mul,Complex.conj_ofReal]
  push_cast
  ring

theorem shift_at_one [NeZero M] (hm : M.Prime) (hl : 2 < M)
    (χ : DirichletCharacter ℂ M) (d : Pulse M) :
    prim (pulseShift χ d) 1 = if χ = 1 then -1/2 else 0 := by
  rw [(pulse_integral hl χ d zero_le_one).2]
  simp_rw [(label_below d _ zero_le_one le_rfl).2]
  split
  · subst χ
    rw [coeff_principal hm,avg_flat hm,Complex.conj_ofReal]
    push_cast
    rfl
  · rename_i hn
    rw [coeff_const_zero hm χ hn,map_zero]

theorem upper_regular (hp : GoodShift p C)
    (hz : ∀ x : ℝ, 0 < x → x < 1 → upperPrim p x = 0) (hu : z.re < 2) :
    MellinConvergent (upperPrim p) (z-2) ∧ DifferentiableAt ℂ (mellin (upperPrim p)) (z-2) := by
  have hc : ContinuousOn (upperPrim p) (Set.Ioi 0) :=
    (prim_cont hp).sub (by fun_prop)
  have h₁ : upperPrim p =O[atTop] (fun x : ℝ => x ^ (-(0:ℝ))) := by
    apply IsBigO.of_bound (C+‖prim p 1‖)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    simp only [upperPrim,min_eq_right hx,Complex.ofReal_one,one_mul,neg_zero,
      Real.rpow_zero,norm_one,mul_one]
    apply (norm_sub_le _ _).trans
    exact add_le_add_left (by simpa [min_eq_right hx] using hp.bound x (zero_le_one.trans hx)) _
  have h₂ : upperPrim p =O[𝓝[>] 0] (fun x : ℝ => x ^ (-(z.re-3))) := by
    apply IsBigO.of_bound 1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx hx'
    simpa only [hz x hx hx',norm_zero,one_mul] using norm_nonneg (x ^ (-(z.re-3)))
  have hh : (z-2).re < 0 := by norm_num; linarith
  have ht : z.re - 3 < (z-2).re := by norm_num
  have hi : LocallyIntegrableOn (upperPrim p) (Set.Ioi 0) volume := hc.locallyIntegrableOn measurableSet_Ioi
  exact ⟨mellinConvergent_of_isBigO_rpow hi h₁ hh h₂ ht,
    mellin_differentiableAt_of_isBigO_rpow hi h₁ hh h₂ ht⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms upper_zero
#print axioms shift_at_one
#print axioms upper_regular
