import DilCenterStep

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem center_eq_sum {M : ℕ} [NeZero M] (hm : M.Prime) (hl : 2 < M)
    (d : Pulse M) (s : ℕ → ℝ → Prop) (hg : TableStep M grid (tableBit s))
    {R : ℝ} (hR : 1 ≤ R) :
    centerCut d s R =
      (∑ χ : DirichletCharacter ℂ M, ∑' n : ℕ, twist χ n *
        dilation (clippedShift (pulseShift χ d) R) (gridCoeff χ s) (n:ℝ)).re := by
  let B := range (⌊R⌋₊+1)
  let F := fun χ : DirichletCharacter ℂ M => fun v : ℝ => ∑ n ∈ B, stepTerm χ d s n v
  have hz (χ : DirichletCharacter ℂ M) (n : ℕ) (hn : n ∉ B)
      (v : ℝ) (hv : v ∈ Set.Ico 1 R) : stepTerm χ d s n v = 0 := by
    have h : R < n := (Nat.floor_lt (zero_le_one.trans hR)).mp
      (Nat.lt_of_succ_le (not_lt.mp (mt mem_range.mpr hn)))
    exact step_zero χ d s hg (zero_lt_one.trans_le hv.1) (hv.2.trans h)
  have he : Set.EqOn (centered d s)
      (fun v => (∑ χ : DirichletCharacter ℂ M, F χ v).re) (Set.Ico 1 R) := by
    intro v hv
    rw [centered_char hm d s hg hv.1]
    apply congrArg Complex.re
    apply sum_congr rfl
    intro χ _
    exact tsum_eq_sum (fun n hn => hz χ n hn v hv)
  have hi (χ : DirichletCharacter ℂ M) (n : ℕ) (_ : n ∈ B) :=
    (step_int hm hl χ d s hg n R).integrable
  have hj (χ : DirichletCharacter ℂ M) (_ : χ ∈ univ) :
      Integrable (F χ) (volume.restrict (Set.Ico 1 R)) := integrable_finsetSum B (hi χ)
  rw [centerCut,setIntegral_congr_fun measurableSet_Ico he]
  refine (integral_re (integrable_finsetSum univ hj)).trans (congrArg Complex.re ?_)
  rw [integral_finsetSum univ hj]
  apply sum_congr rfl
  intro χ _
  unfold F
  rw [integral_finsetSum B (hi χ)]
  have hzero (n : ℕ) (hn : n ∉ B) :
      twist χ n * dilation (clippedShift (pulseShift χ d) R) (gridCoeff χ s) (n:ℝ) = 0 := by
    rw [← step_integral χ d s hg n R]
    exact setIntegral_eq_zero_of_forall_eq_zero (hz χ n hn)
  rw [tsum_eq_sum hzero]
  exact sum_congr rfl (fun n _ => step_integral χ d s hg n R)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms center_eq_sum
