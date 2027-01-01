import CorrBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace Corr
open BandArch

theorem clipped (a b z : ℝ) (h : a ≤ b) :
    max 0 (z-a) - max 0 (z-b) = max 0 (min b z-a) := by
  rcases le_total z b with hz | hz
  · rw [min_eq_right hz,max_eq_left (sub_nonpos.mpr hz),sub_zero]
  · rw [min_eq_left hz,max_eq_right (sub_nonneg.mpr (h.trans hz)),
      max_eq_right (sub_nonneg.mpr hz),max_eq_right (sub_nonneg.mpr h)]
    ring

theorem ramp_rect {a b c d u : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hu : 0 < u) :
    BandArch.rect (fun x y => -(ramp x y u)) a b c d = ov a b c d u := by
  have hd := mul_le_mul_of_nonneg_left hcd hu.le
  unfold BandArch.rect ramp ov
  change -(max 0 (u*d-b)) - -(max 0 (u*c-b)) -
    (-(max 0 (u*d-a)) - -(max 0 (u*c-a))) = _
  rw [show ∀ p q r s : ℝ, -p - -q - (-r - -s) = (r-p) - (s-q) by intros; ring,
      clipped _ _ _ hab, clipped _ _ _ hab]
  rcases le_total (u*c) a with h|h
  · rw [max_eq_left h, max_eq_left (sub_nonpos.mpr (le_trans (min_le_right b (u*c)) h)),sub_zero]
  · rw [max_eq_right h]
    rcases le_total b (u*c) with h'|h'
    · rw [min_eq_left h',min_eq_left (h'.trans hd),sub_self,max_eq_left (sub_nonpos.mpr h')]
    · rw [min_eq_right h',max_eq_right (sub_nonneg.mpr h),
        max_eq_right (sub_nonneg.mpr (h.trans (le_min h' hd))),max_eq_right (sub_nonneg.mpr (le_min h' hd))]
      ring

theorem ov_row (D : Mesh) (i j : ℕ) (u : ℝ) (hu : 0 < u) (hi : i < D.N) (hj : j < D.N) :
    row (fun a b => -(ramp a b u)) D i j =
      ov (cellLeft D.z i) (cellRight D.z i) (cellLeft D.z j) (cellRight D.z j) u :=
  ramp_rect (BandArch.cell D hi).2.le (BandArch.cell D hj).2.le hu

end Corr
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms ov_row
