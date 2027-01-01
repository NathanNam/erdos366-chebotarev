import TailEnd

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {M : ℕ}

/-- Expand one mixed product before summing over characters. -/
theorem profile_mixed (χ : DirichletCharacter ℂ M) (d : Pulse M) (Y : Profile ℕ) (w : ℝ) :
    (conj (wave χ Y w) * errWave χ d w).re =
      charAvg χ (fun a b => Corr.axis Y a w * errAxis d b w) := by
  have he : conj (wave χ Y w) * errWave χ d w =
      (∑ a ∈ Ico 1 M, ∑ b ∈ Ico 1 M,
        (conj (χ (a : ZMod M)) * χ (b : ZMod M)) *
          ((Corr.axis Y a w * errAxis d b w : ℝ) : ℂ)) / ((((M:ℝ)-1)^2 : ℝ) : ℂ) := by
    rw [wave, errWave, map_div₀, map_sub, Complex.conj_natCast, map_one, map_sum,
      div_mul_div_comm, Finset.sum_mul_sum, Complex.ofReal_pow, Complex.ofReal_sub,
      Complex.ofReal_natCast, Complex.ofReal_one, sq]
    congr 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [map_mul, axisC, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [he,Complex.div_ofReal_re,charAvg,Complex.re_sum]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_comm,Complex.re_ofReal_mul,mul_comm]

variable [NeZero M]

/-- Orthogonality selects equal active labels. The two axis weights give exp(-w). -/
theorem profile_orth (hm : M.Prime) (d : Pulse M) (Y : Profile ℕ) (w : ℝ) :
    (∑ χ : DirichletCharacter ℂ M, (conj (wave χ Y w) * errWave χ d w).re) =
      Real.exp w * (pairWith M Y (remainder d) (Real.exp w) / (Real.exp w)^2) := by
  simp_rw [profile_mixed]
  rw [charAvg_sum hm]
  have he (a : ℕ) : Corr.axis Y a w * errAxis d a w =
      (Real.exp w)⁻¹ * ((Y a (Real.exp w):ℝ) * remainder d a (Real.exp w)) := by
    rw [Corr.axis,errAxis,mul_mul_mul_comm,← Real.exp_add,show -w/2 + -w/2 = -w by ring,
      Real.exp_neg]
  simp_rw [he]
  rw [avg_mul_left,pairWith]
  have hp := Real.exp_pos w
  field_simp

/-- Orthogonality and the substitution v = exp w, before any support restriction. -/
theorem profile_pair (hm : M.Prime) (d : Pulse M) (Y : Profile ℕ) :
    (∫ w : ℝ, ∑ χ : DirichletCharacter ℂ M, (conj (wave χ Y w) * errWave χ d w).re) =
      ∫ v in Set.Ioi (0:ℝ), pairWith M Y (remainder d) v / v^2 := by
  rw [← integral_comp_exp]
  apply integral_congr_ae
  filter_upwards with w
  rw [smul_eq_mul]
  exact profile_orth hm d Y w

/-- For the fixed table in the first wave, its support cuts off the entire
integral. Subtracting the common linear term costs precisely B times R. -/
theorem low_pair (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s)) :
    (∫ w : ℝ, ∑ χ : DirichletCharacter ℂ M,
      (conj (wave χ (tableBit s) w) * errWave χ d w).re) =
      lowValue d s - tableB M (tableBit s) * pulseR d := by
  have h0 : grid.z 0 = 1 := by norm_num [grid]
  have h1 : grid.z grid.N = 192 := by norm_num [grid]
  have hi := tableB_avg_integrable h0 hg
  rw [h1] at hi
  rw [profile_pair hm]
  calc
    _ = ∫ v in Set.Ico (1:ℝ) 192, pairWith M (tableBit s) (remainder d) v / v^2 := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun _ hv => zero_lt_one.trans_le hv.1) ?_
      rintro v ⟨hv,ho⟩
      have ho' : v ∉ Set.Ico (grid.z 0) (grid.z grid.N) := by rwa [h0,h1]
      have hz (b : ℕ) (hb : b ∈ Ico 1 M) : (tableBit s b v:ℝ) * remainder d b v = 0 := by
        rw [(hg b hb).off_grid () _ hv ho',Nat.cast_zero,zero_mul]
      rw [pairWith,avg,sum_eq_zero hz,zero_div,zero_div]
    _ = _ := by
      rw [lowValue,tableB_avg h0 hg,h1,leading_eq hm hl,← integral_mul_const,
        ← integral_sub (low_int hm hl d s hg (le_refl 192)).1 (hi.integrable.mul_const _)]
      apply setIntegral_congr_fun measurableSet_Ico
      intro v hv
      have hv0 := zero_lt_one.trans_le hv.1
      simp only [low,pairWith,remainder,mul_sub,avg_minus]
      unfold tableSample
      rw [avg_mul_right]
      field_simp

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms profile_mixed
#print axioms profile_orth
#print axioms profile_pair
#print axioms low_pair
