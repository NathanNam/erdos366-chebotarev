import NullLimit

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {G : Type} {H : Mesh}

open Real

def jointRate (X : ℝ) := (1+log X)^3 / X
def fixedRate (η X : ℝ) := exp (-(η * √(log X)))

theorem joint_zero : Tendsto jointRate atTop (𝓝 0) := by
  have h (n : ℕ) : Tendsto (fun x : ℝ => log x ^ n / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 n (by norm_num)
  have a := (((h 0).add ((h 1).const_mul 3)).add ((h 2).const_mul 3)).add (h 3)
  simp only [mul_zero,zero_add] at a
  refine a.congr' (Eventually.of_forall ?_)
  intro t
  unfold jointRate
  ring

theorem fixed_zero {η : ℝ} (hη : 0 < η) : Tendsto (fixedRate η) atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_sqrt_atTop.comp tendsto_log_atTop).const_mul_atTop hη)

theorem decay {X : ℕ → ℝ} (hx : Tendsto X atTop atTop)
    {p : ℕ → ℝ} {C : ℝ} {r : ℝ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hp : ∀ᶠ i in atTop, |p i| ≤ C*r (X i)) : Tendsto p atTop (𝓝 0) := by
  have hc : Tendsto (fun i => C * r (X i)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using (hr.comp hx).const_mul C
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun _ => abs_nonneg _) hp

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms joint_zero
#print axioms fixed_zero
#print axioms decay
