import CorrFar

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open GainLink.Packet Finset Spectral93 BandArch
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem far_rect (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    BandArch.rect (fun s t => -(Jplus s t)) a b c d +
      BandArch.rect (fun s t => -(Jplus s t)) c d a b = 4 * BandArch.rect farP a b c d := by
  unfold BandArch.rect farP
  linear_combination Jplus_add b c hb hc + Jplus_add a d ha hd -
    Jplus_add b d hb hd - Jplus_add a c ha hc

theorem far_row (D : Mesh) (i j : ℕ) (hi : i < D.N) (hj : j < D.N) :
    row (fun a b => -(Jplus a b)) D i j + row (fun a b => -(Jplus a b)) D j i =
      4 * row farP D i j := by
  obtain ⟨ha,hb⟩ := BandArch.cell D hi
  obtain ⟨hc,hd⟩ := BandArch.cell D hj
  exact far_rect _ _ _ _ ha (ha.trans hb) hc (hc.trans hd)

theorem far_grid (D : Mesh) (x y : ℕ → ℝ) :
    gridSum (fun a b => -(Jplus a b)) D x y +
      gridSum (fun a b => -(Jplus a b)) D y x = 4 * mirror D x y := by
  rw [mirror_sum]
  unfold gridSum
  conv_lhs =>
    rhs
    rw [sum_comm]
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_comm (y j) (x i), ← mul_add, far_row D i j (mem_range.mp hi) (mem_range.mp hj)]
  ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms far_rect
#print axioms far_row
#print axioms far_grid
