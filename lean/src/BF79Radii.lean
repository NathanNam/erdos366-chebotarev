import BF79Width

namespace Erdos366.FreshGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor

theorem shares {d w b a x y z r t s : ℝ} (hp : 0 < d) (hd : d ≤ 1/100)
    (hw : w = d^2/2) (hb : b ≤ d^2) (ha : 5*d ≤ a)
    (hx : -d-w ≤ x ∧ x ≤ -d+w) (hy : d-w ≤ y ∧ y ≤ d+w) (hz : 0-b ≤ z ∧ z ≤ 0+b)
    (hr : 0 ≤ r) (ht : t+s=r) (hv : t*x+s*y=r*z) :
    t ∈ Set.Icc ((1-a)/2*r) ((1+a)/2*r) ∧ s ∈ Set.Icc ((1-a)/2*r) ((1+a)/2*r) := by
  have gap : d ≤ y-x := by nlinarith
  have up := mul_le_mul ha gap (by positivity) (by linarith)
  have ab : |x+y-2*z| ≤ a*(y-x) := by rw [abs_le]; constructor <;> nlinarith
  have e : (t-s)*(y-x) = r*(x+y-2*z) := by linear_combination -(x+y)*ht - 2*hv + 2*(x+y)*ht
  have k : |t-s| ≤ r*a := by
    apply le_of_mul_le_mul_right _ (hp.trans_le gap)
    rw [← abs_of_pos (hp.trans_le gap), ← abs_mul, e, abs_mul, abs_of_nonneg hr,
        abs_of_pos (hp.trans_le gap),mul_assoc]
    exact mul_le_mul_of_nonneg_left ab hr
  have q := abs_le.mp k
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem choose_mid {b m : ℝ} (pb : 0 < b) (pm : 0 < m) (mb : m ≤ axis b) :
    ∃ M : Sector, M ≤ strip 0 b pb ∧ M.mass = m := by
  have co : Continuous axis := by unfold axis; fun_prop (disch := intro; positivity)
  obtain ⟨t, ⟨pl,pu⟩, e⟩ :=
    intermediate_value_Icc pb.le co.continuousOn (show m ∈ Set.Icc (axis 0) (axis b) from
      ⟨by simpa [axis] using pm.le,mb⟩)
  have pt : 0 < t := lt_of_le_of_ne pl (by rintro rfl; simp [axis] at e; linarith)
  exact ⟨strip 0 t pt, Sector.le_iff.mpr ⟨sub_le_sub_left pu _,add_le_add_right pu _⟩,
    (center pt).trans e⟩

end
end Erdos366.FreshGate
