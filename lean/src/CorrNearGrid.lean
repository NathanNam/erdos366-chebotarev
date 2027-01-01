import CorrBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Spectral93 BandArch
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem J_sym (a b : ℝ) :
    -J a b + -J b a = 2*nearP a b + 2*F (min a b) - F a - F b := by
  rcases lt_trichotomy a b with h | h | h
  · rw [J,J,ite_eq_left h,ite_eq_right (not_lt_of_ge h.le),nearP,min_eq_left h.le,
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h.le)]
    ring
  · subst b
    simp only [J,lt_self_iff_false,ite_false,nearP,min_self,sub_self,abs_zero,
      show F 0 = 0 by simp [F]]
    ring
  · rw [J,J,ite_eq_right (not_lt_of_ge h.le),ite_eq_left h,nearP,min_eq_right h.le,
      abs_of_nonneg (sub_nonneg.mpr h.le)]
    ring

theorem near_rect (a b c d : ℝ) :
    BandArch.rect (fun s t => -(J s t)) a b c d +
      BandArch.rect (fun s t => -(J s t)) c d a b =
    2 * BandArch.rect nearP a b c d + 2 * BandArch.rect (fun s t => F (min s t)) a b c d := by
  unfold BandArch.rect
  linear_combination J_sym b d - J_sym b c - J_sym a d + J_sym a c

theorem min_row_zero (D : Mesh) (i j : ℕ) (hi : i < D.N) (hj : j < i) (φ : ℝ → ℝ) :
    row (fun s t => φ (min s t)) D i j = 0 := by
  have hab := (BandArch.cell D hi).2.le
  have hcd := (BandArch.cell D (hj.trans hi)).2.le
  have hbc := cell_link D hi hj
  simp only [row, BandArch.rect]
  rw [min_eq_left hbc,min_eq_left (hbc.trans hcd),min_eq_left (hab.trans hbc),
      min_eq_left (hab.trans (hbc.trans hcd))]
  ring

theorem min_grid (D : Mesh) (x y : ℕ → ℝ) (φ : ℝ → ℝ) :
    gridSum (fun s t => φ (min s t)) D x y =
    ∑ i ∈ range D.N, x i * y i * (φ (cellRight D.z i) - φ (cellLeft D.z i)) := by
  unfold gridSum
  refine sum_congr rfl fun i hi => ?_
  rw [sum_eq_single_of_mem i hi]
  · have hab := (BandArch.cell D (mem_range.mp hi)).2.le
    simp only [row, BandArch.rect]
    rw [min_self,min_self,min_eq_right hab,min_eq_left hab]
    ring
  · intro j hj hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [min_row_zero D i j (mem_range.mp hi) h, mul_zero]
    · rw [row_sym (P := fun s t => φ (min s t)) (fun s t => congrArg φ (min_comm s t)) D i j,
          min_row_zero D j i (mem_range.mp hj) h, mul_zero]

theorem corr_one (D : Mesh) (x y : ℕ → ℝ) :
    corr D x y 1 =
      ∑ i ∈ range D.N, x i * y i * (cellRight D.z i - cellLeft D.z i) := by
  trans gridSum (fun s t => min s t) D x y
  · have hp (s t : ℝ) : -(ramp s t 1) = min s t - t := by
      unfold ramp
      rw [one_mul]
      rcases le_total s t with h | h
      · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
        ring
      · rw [min_eq_right h,max_eq_left (sub_nonpos.mpr h)]
        ring
    unfold corr gridSum
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [row,BandArch.rect,hp]
    ring
  · exact min_grid D x y (fun s => s)

theorem near_sum (D : Mesh) (x y : ℕ → ℝ) :
    gridSum (fun a b => -(J a b)) D x y + gridSum (fun a b => -(J a b)) D y x =
      2 * gridSum nearP D x y + 2 * gridSum (fun a b => F (min a b)) D x y := by
  unfold gridSum
  conv_lhs =>
    rhs
    rw [sum_comm]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (y j) (x i), ← mul_add]
  unfold row
  rw [near_rect]
  ring

theorem near_grid (D : Mesh) (x y : ℕ → ℝ) :
    gridSum (fun a b => -(J a b)) D x y + gridSum (fun a b => -(J a b)) D y x =
      2 * mixed D x y + 2 * (Real.eulerMascheroniConstant + Real.log (2*Real.pi)) *
        corr D x y 1 := by
  rw [near_sum,mixed_sum,min_grid,corr_one,mul_add,add_comm _ (2 * gridSum nearP D x y),
      add_assoc,add_right_inj]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold G
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms J_sym
#print axioms near_rect
#print axioms min_row_zero
#print axioms min_grid
#print axioms corr_one
#print axioms near_sum
#print axioms near_grid
