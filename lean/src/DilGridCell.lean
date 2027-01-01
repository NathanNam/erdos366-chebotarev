import DilBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

/-- Dilation of one grid test is a finite linear combination of translated
tails in multiplicative coordinates. Left samples retain the endpoint convention. -/
theorem grid_expansion (χ : DirichletCharacter ℂ M) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) {p : ℝ → ℂ}
    (hi : ∀ x : ℝ, 0 < x → IntegrableOn (fun v : ℝ => p v / (v:ℂ)^2) (Set.Ioi x))
    {x : ℝ} (hx : 0 < x) :
    dilation p (gridCoeff χ s) x =
    ∑ i ∈ range grid.N, gridCoeff χ s (grid.z i) *
      (cellTail p (grid.z i*x) - cellTail p (grid.z (i+1)*x)) := by
  let a := fun i => grid.z i * x
  let f := fun v : ℝ => gridCoeff χ s (v/x) * (p v / (v:ℂ)^2)
  have hp (i : ℕ) : 0 < a i := mul_pos (grid_pos i) hx
  have hm (i : ℕ) (h : i < grid.N) : a i < a (i+1) :=
    mul_lt_mul_of_pos_right (grid.increasing h.le h (Nat.lt_succ_self i)) hx
  have hc (i : ℕ) (h : i < grid.N) :
      Set.EqOn f (fun v : ℝ => gridCoeff χ s (grid.z i) * (p v / (v:ℂ)^2))
        (Set.Ico (a i) (a (i+1))) := by
    intro v hv
    have hmem : v/x ∈ Set.Ico (grid.z i) (grid.z (i+1)) :=
      ⟨(le_div_iff₀ hx).mpr hv.1,(div_lt_iff₀ hx).mpr hv.2⟩
    refine congrArg (· * (p v / (v:ℂ)^2)) ?_
    unfold gridCoeff coeff
    congr 1
    apply sum_congr rfl
    intro b hb
    have he : tableBit s b (v/x) = tableBit s b (grid.z i) :=
      (hg b hb).on_cell () i h _ hmem
    simp only [tableSample,he]
  have hi' (i : ℕ) (h : i < grid.N) : IntervalIntegrable f volume (a i) (a (i+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ico_of_le (hm i h).le,
      integrableOn_congr_fun (hc i h) measurableSet_Ico,
      ← intervalIntegrable_iff_integrableOn_Ico_of_le (hm i h).le,
      intervalIntegrable_iff_integrableOn_Ioc_of_le (hm i h).le]
    exact ((hi _ (hp i)).mono_set Set.Ioc_subset_Ioi_self).integrable.const_mul _
  have he : (∫ v in Set.Ioi 0, f v) = ∫ v in Set.Ico (a 0) (a grid.N), f v := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ hv => (hp 0).trans_le hv.1)
    intro v hv
    have hn : v/x ∉ Set.Ico (grid.z 0) (grid.z grid.N) :=
      fun h => hv.2 ⟨(le_div_iff₀ hx).mp h.1,(div_lt_iff₀ hx).mp h.2⟩
    have hz (b : ℕ) (hb : b ∈ Ico 1 M) :
        χ (b : ZMod M) * (tableSample (tableBit s) (v/x) b:ℂ) = 0 := by
      have hn' : tableBit s b (v/x) = 0 := (hg b hb).off_grid () _ (div_pos hv.1 hx) hn
      simp [tableSample,hn']
    unfold f gridCoeff
    rw [coeff,sum_eq_zero hz,zero_div,zero_mul]
  have h0 : a 0 ≤ a grid.N := mul_le_mul_of_nonneg_right
    (grid.increasing.monotoneOn (show 0 ≤ grid.N from Nat.zero_le _)
      (show grid.N ≤ grid.N from le_rfl) (Nat.zero_le _)) hx.le
  change (∫ v in Set.Ioi 0, f v) = _
  rw [he,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le h0,
    ← intervalIntegral.sum_integral_adjacent_intervals hi']
  apply sum_congr rfl
  intro i hi''
  have h := mem_range.mp hi''
  have hsub := Set.Ioi_subset_Ioi (hm i h).le
  rw [intervalIntegral.integral_of_le (hm i h).le,← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico (hc i h),integral_const_mul,
    integral_Ico_eq_integral_Ioc,← Set.Ioi_sdiff_Ioi,
    setIntegral_sdiff measurableSet_Ioi (hi _ (hp i)) hsub]
  rfl

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms grid_expansion
