import DilGridCell

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ}

theorem grid_bound (χ : DirichletCharacter ℂ M) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) {p : ℝ → ℂ}
    (hi : ∀ x : ℝ, 0 < x → IntegrableOn (fun v : ℝ => p v / (v:ℂ)^2) (Set.Ioi x))
    {K : ℝ} (hb : ∀ x : ℝ, 0 < x → ‖cellTail p x‖ ≤ K / x^2) :
    ∃ C : ℝ, ∀ x : ℝ, 0 < x → ‖dilation p (gridCoeff χ s) x‖ ≤ C / x^2 := by
  refine ⟨∑ i ∈ range grid.N, ‖gridCoeff χ s (grid.z i)‖ *
    (K / (grid.z i)^2 + K / (grid.z (i+1))^2),?_⟩
  intro x hx
  rw [grid_expansion χ s hg hi hx,sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,mul_div_assoc,add_div]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sub_le ..).trans
  rw [← div_mul_eq_div_div,← div_mul_eq_div_div,← mul_pow,← mul_pow]
  exact add_le_add (hb _ (mul_pos (grid_pos i) hx)) (hb _ (mul_pos (grid_pos (i+1)) hx))

theorem grid_continuous (χ : DirichletCharacter ℂ M) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) {p : ℝ → ℂ}
    (hi : ∀ x : ℝ, 0 < x → IntegrableOn (fun v : ℝ => p v / (v:ℂ)^2) (Set.Ioi x))
    (hc : ContinuousOn (cellTail p) (Set.Ioi 0)) :
    ContinuousOn (dilation p (gridCoeff χ s)) (Set.Ioi 0) := by
  have hs (i : ℕ) : ContinuousOn (fun x => cellTail p (grid.z i*x)) (Set.Ioi 0) :=
    hc.comp (continuousOn_const.mul continuousOn_id) (fun x hx => mul_pos (grid_pos i) hx)
  refine ContinuousOn.congr ?_ (fun x hx => grid_expansion χ s hg hi hx)
  exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ((hs i).sub (hs (i+1)))

/-- Each cell yields its two Mellin endpoints. This keeps the frequency
integral inside the cell until after the tail subtraction. -/
theorem grid_mellin_cell {p : ℝ → ℂ} {z T : ℂ} (ht : HasMellin (cellTail p) z (T / z))
    (c : ℂ) (i : ℕ) :
    HasMellin (fun x => c * (cellTail p (grid.z i*x) - cellTail p (grid.z (i+1)*x))) z
      ((((grid.z i:ℂ)^(-z) - (grid.z (i+1):ℂ)^(-z))/z) * c * T) := by
  have h (j : ℕ) : MellinConvergent (fun x => cellTail p (grid.z j*x)) z :=
    (MellinConvergent.comp_mul_left (grid_pos j)).mpr ht.1
  have hsub := hasMellin_sub (h i) (h (i+1))
  refine ⟨hsub.1.const_smul c,?_⟩
  change mellin (fun x => c • (cellTail p (grid.z i*x) - cellTail p (grid.z (i+1)*x))) z = _
  rw [mellin_const_smul,hsub.2,mellin_comp_mul_left _ _ (grid_pos i),
    mellin_comp_mul_left _ _ (grid_pos (i+1)),ht.2]
  simp only [smul_eq_mul]
  ring

theorem grid_result (χ : DirichletCharacter ℂ M) (s : ℕ → ℝ → Prop)
    (hg : TableStep M grid (tableBit s)) {p : ℝ → ℂ}
    (hi : ∀ x : ℝ, 0 < x → IntegrableOn (fun v : ℝ => p v / (v:ℂ)^2) (Set.Ioi x))
    {z T : ℂ} (hz : z ≠ 0) (ht : HasMellin (cellTail p) z (T / z)) :
    HasMellin (dilation p (gridCoeff χ s)) z (mellin (gridCoeff χ s) (-z) * T) := by
  let F := fun (i : ℕ) (x : ℝ) => (x:ℂ)^(z-1) •
    (gridCoeff χ s (grid.z i) * (cellTail p (grid.z i*x) - cellTail p (grid.z (i+1)*x)))
  have hF (i : ℕ) (_ : i ∈ range grid.N) : IntegrableOn (F i) (Set.Ioi 0) :=
    (grid_mellin_cell ht (gridCoeff χ s (grid.z i)) i).1
  have he : Set.EqOn (fun x : ℝ => (x:ℂ)^(z-1) • dilation p (gridCoeff χ s) x)
      (fun x => ∑ i ∈ range grid.N, F i x) (Set.Ioi 0) := by
    intro x hx
    dsimp only
    rw [grid_expansion χ s hg hi hx,smul_sum]
  constructor
  · exact (integrableOn_congr_fun he measurableSet_Ioi).mpr (integrable_finsetSum _ hF)
  · have hg' : mellin (gridCoeff χ s) (-z) = _ := (table_mellin χ hg hz).2
    rw [hg',sum_mul,mellin,setIntegral_congr_fun measurableSet_Ioi he, integral_finsetSum _ hF]
    apply sum_congr rfl
    intro i _
    exact (grid_mellin_cell ht (gridCoeff χ s (grid.z i)) i).2

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms grid_bound
#print axioms grid_continuous
#print axioms grid_mellin_cell
#print axioms grid_result
