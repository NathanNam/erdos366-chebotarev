import TailAxisBound

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {M : ℕ}

theorem axis_decay_integrable : Integrable (fun w : ℝ => Real.exp (-|w|/4)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · apply (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ)<1/4) 0).congr_fun _ measurableSet_Iic
    intro w hw
    dsimp only
    rw [abs_of_nonpos (Set.mem_Iic.mp hw)]
    congr 1
    ring
  · apply (integrableOn_exp_mul_Ioi (by norm_num : (-1/4:ℝ)<0) 0).congr_fun _ measurableSet_Ioi
    intro w hw
    dsimp only
    rw [abs_of_pos (Set.mem_Ioi.mp hw)]
    congr 1
    ring

theorem errAxis_ready (hm : M.Prime) (hl : 2 < M) (d : Pulse M)
    {b : ℕ} (hb : b ∈ Ico 1 M) :
    Integrable (errAxis d b) ∧ MemLp (errAxis d b) 2 volume := by
  have hi : Integrable (errAxis d b) :=
    (axis_decay_integrable.const_mul (|leading d| + 12)).mono'
      (errAxis_measurable d b).aestronglyMeasurable (Eventually.of_forall (errAxis_bound hm hl d hb))
  refine ⟨hi,(memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr ?_⟩
  simp only [sq]
  apply hi.mul_bdd (c := |leading d| + 12) hi.aestronglyMeasurable
  filter_upwards with w
  exact (errAxis_bound hm hl d hb w).trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg w])))

theorem errWave_ready (hm : M.Prime) (hl : 2 < M) (χ : DirichletCharacter ℂ M)
    (d : Pulse M) :
    Integrable (errWave χ d) ∧ MemLp (errWave χ d) 2 volume := by
  let f := fun b : ℕ => fun w : ℝ => χ (b : ZMod M) * (errAxis d b w : ℂ)
  have hi : ∀ b ∈ Ico 1 M, Integrable (f b) := by
    intro b hb
    exact (errAxis_ready hm hl d hb).1.ofReal.const_mul _
  have hj : ∀ b ∈ Ico 1 M, MemLp (f b) 2 volume := by
    intro b hb
    exact ((errAxis_ready hm hl d hb).2.ofReal (K := ℂ)).const_mul _
  have ew : errWave χ d = fun w => (∑ b ∈ Ico 1 M, f b w) * ((M:ℂ)-1)⁻¹ := by
    funext w
    exact div_eq_mul_inv _ _
  rw [ew]
  exact ⟨(integrable_finsetSum _ hi).mul_const _,(memLp_finsetSum _ hj).mul_const _⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms axis_decay_integrable
#print axioms errAxis_ready
#print axioms errWave_ready
