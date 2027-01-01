import ChainEnd

/-! Approximate an inverse diagonal normalization at all embeddings
at once. In the constant-profile case positive rationals suffice. -/
namespace Global366.SlotEnergy.Component.SymBlock
open Filter Matrix
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem rational_scales {I : Type} (p : I → ℝ) :
    ∃ r : ℕ → I → ℚ, (∀ l i, 0 < r l i) ∧
      ∀ i, Tendsto (fun l => (r l i : ℝ)) atTop (𝓝 (Real.exp (-p i))) := by
  have h (l : ℕ) (i : I) : ∃ a : ℚ, Real.exp (-p i) < (a : ℝ) ∧
      (a : ℝ) < Real.exp (-p i) + 1 / ((l : ℝ)+1) :=
    exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
  choose r hr hu using h
  refine ⟨r,fun l i => Rat.cast_pos.mp ((Real.exp_pos _).trans (hr l i)),?_⟩
  intro i
  have ht := tendsto_const_nhds (x:=Real.exp (-p i)) |>.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun l => (hr l i).le) (fun l => (hu l i).le)

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [NumberField K]

theorem limit_scaled_rows (M H : Matrix I I K) (τ : K →ₐ[ℚ] ℂ)
    {r : ℕ → I → K} {a : I → ℂ}
    (h : ∀ i, Tendsto (fun l => τ (r l i)) atTop (𝓝 (a i))) (i j : I) :
    Tendsto (fun l => τ ((M * (Matrix.diagonal (r l) * H)) i j)) atTop
      (𝓝 (((M.map τ) * (Matrix.diagonal a * (H.map τ))) i j)) := by
  simp only [Matrix.mul_apply,Matrix.diagonal_apply,Matrix.map_apply,map_sum,map_mul]
  apply tendsto_finsetSum
  intro k _
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro b _
  by_cases he : k = b
  · simp only [ite_eq_left he]
    exact (h k).mul_const _
  · simp only [ite_eq_right he,zero_mul,map_zero]
    exact tendsto_const_nhds

theorem approx_rows (M H : Matrix I I K) (p : I → ℝ) :
    ∃ r : ℕ → I → K, (∀ l i, r l i ≠ 0) ∧
      ∀ (τ : K →ₐ[ℚ] ℂ) i j,
        Tendsto (fun l => τ ((M * (Matrix.diagonal (r l) * H)) i j)) atTop
          (𝓝 (((M.map τ) * (Matrix.diagonal (fun u => (Real.exp (-p u) : ℂ)) *
            (H.map τ))) i j)) := by
  obtain ⟨r,hr,ht⟩ := rational_scales p
  refine ⟨fun l i => (r l i : K),fun l i => ?_,fun τ => limit_scaled_rows M H τ ?_⟩
  · exact Rat.cast_ne_zero.mpr (hr l i).ne'
  · intro i
    simp only [map_ratCast]
    exact (Complex.continuous_ofReal.tendsto _).comp (ht i)

end
end Global366.SlotEnergy.Component.SymBlock
open Global366.SlotEnergy.Component.SymBlock
#print axioms rational_scales
#print axioms limit_scaled_rows
#print axioms approx_rows
