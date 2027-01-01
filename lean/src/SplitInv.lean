import OcticGlobal

namespace Split366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1300

variable {p : Nat.Primes} {x : PadicAlgCl p.val} {m q g : ℝ}

theorem flipJet {b : Bool} (h : JBound (x - ε b) m (m-1)) (hm : 0 < m) :
    JBound (x⁻¹ - ε b) m (m-1) := by
  have hs : JExact (ε b : PadicAlgCl p.val) 0 0 := by
    cases b
    · exact JExact.one.neg
    · exact JExact.one
  have hu := hs.add_of_lt h hm
  rw [add_sub_cancel] at hu
  have hx : JExact x 0 (0-1) := hu.mono (le_min (by linarith) (by linarith))
  have hv := h.div_loss hx
  rw [sub_zero] at hv
  have hn := hx.val.ne
  cases b
  · have he : x⁻¹ - ε false = (x - ε false) / x := by
      simp only [ε,Bool.false_eq_true,ite_false]
      field_simp
      ring
    rwa [he]
  · have he : x⁻¹ - ε true = -((x - ε true) / x) := by
      simp only [ε,ite_true]
      field_simp
      ring
    rw [he]
    exact hv.neg

theorem flipLocal (h : hex.Local p q x g) : hex.Local p q x⁻¹ g := by
  have h0 : 0 ≤ hex.vd p.val := by unfold vd wild; split_ifs <;> norm_num
  have h1 : 0 ≤ hex.wild p.val := by unfold wild; split_ifs <;> norm_num
  cases h with
  | inactive hx hd hg =>
    apply Local.inactive hx.inv_loss hd
    rwa [abs_neg]
  | active b c d hx hm hc hd hd0 hdc hg =>
    exact Local.active b c d (flipJet hx (by linarith)) hm hc hd hd0 hdc hg
  | light b hx hm hg =>
    exact Local.light b (flipJet hx (by linarith)) hm hg

end
end Split366
#print axioms Split366.flipJet
#print axioms Split366.flipLocal
