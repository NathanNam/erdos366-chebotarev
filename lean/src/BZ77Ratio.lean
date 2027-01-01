import BY78Mass
namespace Erdos366.DriftGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open Filter Real OAI.NumberTheory.Beal
open Erdos366.LeafScale Erdos366.RawPacket Erdos366.ShadowAngles
open Erdos366.ShadowGate Erdos366.SameGate
open scoped Classical Topology

/-- A step is controlled in log frequency, irrespective of the chosen child. -/
def Step (η w : ℝ) : Prop := 0 < w ∧ |log (2*w)| ≤ 40*η

theorem log_step {η w : ℝ} (hη : 0 < η) (hl : η ≤ 1/64)
    (hw : |2*w-1| ≤ 20*η) : Step η w := by
  obtain ⟨a,b⟩ := abs_le.mp hw
  have hw' : 1/2 ≤ 2*w := by linarith
  have hp : 0 < 2*w := by linarith
  refine ⟨by linarith,abs_le.mpr ⟨?_,?_⟩⟩
  · have inv : (2*w)⁻¹ - 1 ≤ 40*η := by
      rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ hp]
      nlinarith
    have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at h
    linarith
  · linarith [log_le_sub_one_of_pos hp]

/-- The entire interval between admissible values has the same bound. -/
theorem step_between {η a w b : ℝ} (ha : Step η a) (hb : Step η b)
    (u : a ≤ w) (v : w ≤ b) : Step η w := by
  have h := ha.1.trans_le u
  refine ⟨h,abs_le.mpr ⟨(abs_le.mp ha.2).1.trans ?_, le_trans ?_ (abs_le.mp hb.2).2⟩⟩
  · exact log_le_log (mul_pos (by norm_num) ha.1) (by linarith)
  · exact log_le_log (mul_pos (by norm_num) h) (by linarith)

/-- Apply the same affine change of coordinate to all three slopes.
The numerator for one child has the opposite sign for the other. -/
theorem affine_step {η x m z c t : ℝ}
    (hη : 0 < η) (hl : η ≤ 1/64) (ht : 0 < t)
    (hx : |(x-c)/t + η| ≤ 9*η^2) (hm : |(m-c)/t| ≤ η^2)
    (hz : |(z-c)/t - η| ≤ 9*η^2) :
    Step η ((z-m)/(z-x)) ∧ Step η ((m-x)/(z-x)) := by
  obtain ⟨xl,xu⟩ := abs_le.mp hx
  obtain ⟨ml,mu⟩ := abs_le.mp hm
  obtain ⟨zl,zu⟩ := abs_le.mp hz
  have gap : η ≤ (z-x)/t := by
    rw [show (z-x)/t = (z-c)/t - (x-c)/t by ring]
    nlinarith
  have top : |(z+x-2*m)/t| ≤ 20*η^2 := by
    rw [show (z+x-2*m)/t = (z-c)/t + (x-c)/t - 2*((m-c)/t) by ring]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have zx : 0 < z-x := (div_pos_iff_of_pos_right ht).mp (hη.trans_le gap)
  have h : |(z+x-2*m)/(z-x)| ≤ 20*η := by
    rw [show (z+x-2*m)/(z-x) = ((z+x-2*m)/t)/((z-x)/t) by field_simp,abs_div,abs_of_pos (hη.trans_le gap),
      div_le_iff₀ (hη.trans_le gap)]
    nlinarith [mul_le_mul_of_nonneg_left gap hη.le]
  constructor
  · apply log_step hη hl
    rwa [show 2*((z-m)/(z-x))-1 = (z+x-2*m)/(z-x) by field_simp;ring]
  · apply log_step hη hl
    rwa [show 2*((m-x)/(z-x))-1 = -((z+x-2*m)/(z-x)) by field_simp;ring, abs_neg]

end
end Erdos366.DriftGate
