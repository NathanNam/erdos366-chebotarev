import DilCenter
import DilCut
import DilSeries

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} [NeZero M] {z : ℂ}
variable (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s))

include hm hl hg

omit [NeZero M] in
theorem clipped_tends :
    Tendsto (fun R : ℝ => ∑' n : ℕ, twist χ n *
      dilation (clippedShift (pulseShift χ d) R) (gridCoeff χ s) (n:ℝ))
        atTop (𝓝 (gridB χ d s 1)) := by
  obtain ⟨C,hC⟩ := grid_cut_bound hm hl χ d s hg
  simp only [gridB,dilSeries,mul_one]
  refine tendsto_tsum_of_dominated_convergence
    (f:=fun R : ℝ => fun n : ℕ => twist χ n *
      dilation (clippedShift (pulseShift χ d) R) (gridCoeff χ s) (n:ℝ))
    ((twist_summable χ).mul_right C) ?_ ?_
  · intro n
    by_cases hn : n = 0
    · simp [hn,twist]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (192*(n:ℝ))] with R hR
    rw [grid_cut_eq χ d s hg hn' hR]
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    intro n
    by_cases hn : n = 0
    · simp [hn,twist]
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hC R hR _ hn') (norm_nonneg _)).trans_eq ?_
    ring

theorem center_at_one :
    centerValue d s = (∑ ψ : DirichletCharacter ℂ M, gridB ψ d s 1).re := by
  have h := tendsto_finsetSum univ (fun ψ _ => clipped_tends hm hl ψ d s hg)
  have ht : Tendsto (centerCut d s) atTop
      (𝓝 ((∑ ψ : DirichletCharacter ℂ M, gridB ψ d s 1).re)) := by
    apply (Complex.continuous_re.continuousAt.tendsto.comp h).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    exact (center_eq_sum hm hl d s hg hR).symm
  exact tendsto_nhds_unique (tendsto_nhds_limUnder (centered_limit hm hl d hg).2) ht

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms clipped_tends
#print axioms center_at_one
