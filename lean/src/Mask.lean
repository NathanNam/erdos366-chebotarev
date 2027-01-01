import Triangle

namespace Erdos366.CarryCut
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open MeasureTheory OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

theorem width_bound (K : Sector) (P : Plane) (a d t : ℝ) (ht : 0 < t)
    {B : Set ℝ} (m : MeasurableSet B) (lo : Set.Iio a ⊆ B) (hi : B ⊆ Set.Iic a)
    (hm : slopeVol.real B = (1+a/√(1+a^2))/2)
    (hp : ∀ s ∈ K, temp s P = if s ∈ B then -(t*(a+d-s)) else t*(a+d-s)) :
    K.w ({0} ∪ {P}) - K.w {0} ≤ t/2 * (d^2/2) := by
  let f := fun s => max (temp s P) 0
  have fi : Integrable f slopeVol := (integrable_temp P).sup (integrable_const _)
  have e : K.w ({0} ∪ {P}) - K.w {0} = K.width f := by
    rw [Finset.union_comm,Finset.singleton_union,Sector.w_pair]
    simp [f]
  rw [e,Sector.width,← integral_indicator K.measurableSet]
  have errI := err_integrable m a d
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (area m a d hm) (by positivity : 0 ≤ t/2))
  rw [← integral_const_mul]
  refine integral_mono (fi.indicator K.measurableSet) (errI.const_mul (t/2)) ?_
  intro s
  change (K : Set ℝ).indicator f s ≤ t/2 * err B a d s
  rw [side lo hi]
  have hl := mul_le_mul_of_nonneg_left (le_abs_self (a+d-s)) ht.le
  have hr := mul_le_mul_of_nonneg_left (neg_le_abs (a+d-s)) ht.le
  by_cases h : s ∈ (K : Set ℝ)
  · rw [Set.indicator_of_mem h]
    unfold f
    rw [hp s h]
    split <;> apply max_le <;> linarith
  · rw [Set.indicator_of_notMem h]
    split <;> linarith

/-- Either orientation. The site has temperature H at the cut, at least H on
the retained interval and the exact triangular area bound on the other side. -/
theorem site (J K : Sector) (a H t : ℝ) (ht : 0 < t)
    (hadj : (K.hi ≤ a ∧ a ≤ J.lo) ∨ (J.hi ≤ a ∧ a ≤ K.lo)) :
    ∃ P : Plane, temp a P = H ∧ (∀ s ∈ J, H ≤ temp s P) ∧
      K.w ({0} ∪ {P}) - K.w {0} ≤ H^2/(4*t) := by
  rcases hadj with ⟨hk,hj⟩ | ⟨hj,hk⟩
  · let P : Plane := !₂[t,H-t*a]
    have he (s : ℝ) : temp s P = t*s + (H-t*a) := by simp [P,temp]
    refine ⟨P,by rw [he]; ring,?_,?_⟩
    · intro s hs
      rw [he]
      linarith [mul_le_mul_of_nonneg_left (hj.trans (Sector.mem_iff.mp hs).1) ht.le]
    have h := width_bound K P a (-H/t) t ht measurableSet_Iic Set.Iio_subset_Iic_self
      (le_refl _) (slopeVol_Iic a) (by
        intro s hs
        rw [he,ite_eq_left (show s ∈ Set.Iic a from (Sector.mem_iff.mp hs).2.trans hk)]
        field_simp
        ring)
    exact h.trans_eq (by field_simp; ring)
  · let P : Plane := !₂[-t,H+t*a]
    have he (s : ℝ) : temp s P = -t*s + (H+t*a) := by simp [P,temp]
    refine ⟨P,by rw [he]; ring,?_,?_⟩
    · intro s hs
      rw [he]
      linarith [mul_le_mul_of_nonneg_left ((Sector.mem_iff.mp hs).2.trans hj) ht.le]
    have h := width_bound K P a (H/t) t ht measurableSet_Iio (le_refl _)
      Set.Iio_subset_Iic_self (slopeVol_Iio a) (by
        intro s hs
        have hn : s ∉ Set.Iio a := not_lt.mpr (hk.trans (Sector.mem_iff.mp hs).1)
        rw [he,ite_eq_right hn]
        field_simp
        ring)
    exact h.trans_eq (by field_simp; ring)

end
end Erdos366.CarryCut
