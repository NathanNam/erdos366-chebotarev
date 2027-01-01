import PlanBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch FourierTransform
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M : ℕ} {X : Profile ℕ}

/-- Both transform conventions are available on every active label. -/
def Ready (M : ℕ) (X : Profile ℕ) : Prop :=
  ∀ a ∈ Ico 1 M, Integrable (axis X a) ∧ MemLp (axis X a) 2 volume

theorem ready_pulse (d : Pulse M) : Ready M (fullPulse d) :=
  fun a _ => ⟨pulse_axis_integrable d a, pulse_axis_memLp d a⟩

theorem ready_test (s : ℕ → ℝ → Prop) (h : TableStep M grid (tableBit s)) :
    Ready M (tableBit s) :=
  fun _ ha => ⟨test_axis_integrable s h ha, table_axis_memLp h ha⟩

theorem Ready.axes {a : ℕ} (hx : Ready M X) (ha : a ∈ Ico 1 M) :
    Integrable (axisC X a) ∧ MemLp (axisC X a) 2 volume :=
  ⟨(hx a ha).1.ofReal, (hx a ha).2.ofReal⟩

theorem Ready.waves (hx : Ready M X) (χ : DirichletCharacter ℂ M) :
    Integrable (wave χ X) ∧ MemLp (wave χ X) 2 volume := by
  let F (a : ℕ) (w : ℝ) := χ (a : ZMod M) * axisC X a w
  have i : ∀ a ∈ Ico 1 M, Integrable (F a) :=
    fun _ ha => (hx.axes ha).1.const_mul _
  have j : ∀ a ∈ Ico 1 M, MemLp (F a) 2 volume :=
    fun _ ha => (hx.axes ha).2.const_mul _
  refine ⟨(integrable_finsetSum _ i).div_const _, ?_⟩
  unfold wave
  simp only [div_eq_mul_inv]
  exact (memLp_finsetSum _ j).mul_const _

theorem sub_mp (t : ℝ) : MeasurePreserving (fun w : ℝ => w-t) volume volume := by
  simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-t)

theorem Ready.cross {Y : Profile ℕ} (hx : Ready M X) (hy : Ready M Y) (t : ℝ) :
    ∀ a ∈ Ico 1 M, ∀ b ∈ Ico 1 M,
      Integrable (fun w : ℝ => axis X a w * axis Y b (w-t)) :=
  fun _ ha _ hb => (hx _ ha).2.integrable_mul ((hy _ hb).2.comp_measurePreserving (sub_mp t))

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms Ready
#print axioms ready_pulse
#print axioms ready_test
#print axioms Ready.axes
#print axioms Ready.waves
#print axioms sub_mp
#print axioms Ready.cross
