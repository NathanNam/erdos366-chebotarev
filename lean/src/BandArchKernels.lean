import BandArchStieltjes

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open GainLink.Packet Finset Filter MeasureTheory Spectral93
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

namespace BandArch
variable {D E : Mesh} {i j M : ℕ}

def nearP (x y : ℝ) := F |x-y| / 2
def farP (x y : ℝ) := F (x+y) / 4
def G (x : ℝ) := F x - x * (Real.eulerMascheroniConstant + Real.log (2*Real.pi))
def rect (P : ℝ → ℝ → ℝ) (a b c d : ℝ) := P b d - P b c - (P a d - P a c)
def row (P : ℝ → ℝ → ℝ) (D : Mesh) (i j : ℕ) :=
  rect P (cellLeft D.z i) (cellRight D.z i) (cellLeft D.z j) (cellRight D.z j)

theorem near_sym (x y : ℝ) : nearP x y = nearP y x := by
  rw [nearP,nearP,abs_sub_comm]
theorem far_sym (x y : ℝ) : farP x y = farP y x := by rw [farP,farP,add_comm]

theorem row_sym {P : ℝ → ℝ → ℝ} (hs : ∀ x y, P x y = P y x) (D : Mesh) (i j : ℕ) :
    row P D i j = row P D j i := by
  unfold row rect
  rw [hs (cellRight D.z i) (cellRight D.z j), hs (cellRight D.z i) (cellLeft D.z j),
      hs (cellLeft D.z i) (cellRight D.z j), hs (cellLeft D.z i) (cellLeft D.z j)]
  ring

theorem cell (D : Mesh) (hi : i < D.N) :
    0 < cellLeft D.z i ∧ cellLeft D.z i < cellRight D.z i := by
  exact ⟨one_div_pos.mpr (D.positive.trans_le (zle D hi)),
    one_div_lt_one_div_of_lt (D.positive.trans_le (zle D hi.le)) (zlt D hi)⟩

theorem cell_link (D : Mesh) (hi : i < D.N) (hj : j < i) :
    cellRight D.z i ≤ cellLeft D.z j := by
  apply one_div_le_one_div_of_le (D.positive.trans_le (zle D (Nat.succ_le_iff.mpr (hj.trans hi))))
  exact D.increasing.monotoneOn (Nat.succ_le_iff.mpr (hj.trans hi)) hi.le hj

theorem near_diag (a b : ℝ) (h : a ≤ b) :
    rect nearP a b a b = -F (b-a) := by
  simp only [rect,nearP,sub_self,abs_zero,abs_of_nonneg (sub_nonneg.mpr h),
    abs_sub_comm a b,show F 0 = 0 by simp [F]]
  ring

theorem near_cross {a b c d : ℝ} (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d)
    (u v : ℝ) :
    cross a b u c d v = u*v*rect nearP a b c d := by
  unfold cross rect nearP
  rw [abs_sub_comm a c,abs_sub_comm a d,abs_sub_comm b c,abs_sub_comm b d,
    abs_of_nonneg (sub_nonneg.mpr hb),abs_of_nonneg (sub_nonneg.mpr (ha.trans hb)),
    abs_of_nonneg (sub_nonneg.mpr (hb.trans hc)),abs_of_nonneg (sub_nonneg.mpr (ha.trans (hb.trans hc)))]
  ring

theorem diag_row (c d : ℕ → ℝ) (hi : i < D.N) :
    gridDiag D.z (c+d) i - gridDiag D.z c i - gridDiag D.z d i =
    c i*d i*(G (cellRight D.z i) - G (cellLeft D.z i)) + c i*d i*row nearP D i i := by
  obtain ⟨ha,hb⟩ := cell D hi
  simp only [gridDiag, diagonalSource, Pi.add_apply, diagonal_eq ha hb, row, near_diag _ _ hb.le,
    Spectral93.diagonal, G]
  ring

theorem cross_row (c d : ℕ → ℝ) (hi : i < D.N) (hj : j < i) :
    gridCross D.z (c+d) i j - gridCross D.z c i j - gridCross D.z d i j =
      c i*d j*row nearP D i j + c j*d i*row nearP D j i := by
  have h := (cell D hi).2.le
  have h' := (cell D (hj.trans hi)).2.le
  have h'' := cell_link D hi hj
  rw [row_sym near_sym D j i]
  simp only [gridCross,crossSource,Pi.add_apply,cross_integral h h'' h',near_cross h h'' h',row]
  ring

theorem mirror_row (c d : ℕ → ℝ) (hi : i < D.N) (hj : j < D.N) :
    gridReflect D.z c d i j = c i*d j*row farP D i j := by
  obtain ⟨ha,hb⟩ := cell D hi
  obtain ⟨hc,hd⟩ := cell D hj
  rw [gridReflect, reflectionSource, reflection_integral ha (ha.trans hb) hc hd.le]
  unfold Spectral93.reflection row rect farP
  ring

end BandArch
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.BandArch
#print axioms diag_row
#print axioms cross_row
#print axioms mirror_row
