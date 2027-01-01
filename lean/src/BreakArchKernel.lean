import BreakArchEval

/-! Endpoint kernels in reciprocal coordinates. The positive part puts
the equal-label cross term entirely below the diagonal. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000

namespace Ends
open Real Spectral93

def diagFn (s : ℝ) : ℝ :=
  ((1/s)*(eulerMascheroniConstant + log (2*π)) - F (1/s))/2

def forward (s t : ℝ) : ℝ := F (max (1/t - 1/s) 0) / 2

def reflected (s t : ℝ) : ℝ := F (1/s + 1/t) / 4

def block (z : ℕ → ℝ) (p q : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (l m : ℕ) : ℝ :=
  p (z l) * q (z m) *
    (k (z (l+1)) (z (m+1)) - k (z (l+1)) (z m) -
     k (z l) (z (m+1)) + k (z l) (z m))

theorem square_sum (D : Mesh) (p q : ℝ → ℝ) (k : ℝ → ℝ → ℝ) :
    square D p q k = ∑ l ∈ range D.N, ∑ m ∈ range D.N, block D.z p q k l m := by
  unfold square eval
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun _ _ => by unfold block; ring

variable {D : Mesh} {l m : ℕ}

theorem reciprocals (hm : m < D.N) :
    0 < 1/D.z (m+1) ∧ 1/D.z (m+1) < 1/D.z m := by
  have hp := D.positive.trans_le (D.increasing.monotoneOn (Nat.zero_le _) hm.le (Nat.zero_le m))
  have ht : D.z m < D.z (m+1) := D.increasing hm.le hm (Nat.lt_succ_self _)
  exact ⟨one_div_pos.mpr (hp.trans ht),one_div_lt_one_div_of_lt hp ht⟩

theorem separated (hm : m < l) (hl : l < D.N) :
    1/D.z l ≤ 1/D.z (m+1) := by
  have hw := reciprocals (hm.trans hl)
  have hp := one_div_pos.mp hw.1
  exact one_div_le_one_div_of_le hp (D.increasing.monotoneOn (hm.trans hl) hl.le hm)

theorem diag_block (p : ℝ → ℝ) (hm : m < D.N) :
    gridDiag D.z (p ∘ D.z) m =
    (p (D.z m))^2 * (diagFn (D.z (m+1)) - diagFn (D.z m)) +
      block D.z p p forward m m := by
  obtain ⟨ha,hb⟩ := reciprocals hm
  have hz : F 0 = 0 := by simp [F]
  unfold gridDiag cellLeft cellRight diagonalSource
  rw [diagonal_eq ha hb]
  simp only [diagonal,diagFn,block,forward,Function.comp_apply,sub_self,max_self,
    max_eq_left (sub_nonneg.mpr hb.le), max_eq_right (sub_nonpos.mpr hb.le),hz]
  ring

theorem cross_block (p : ℝ → ℝ) (hm : m < l) (hl : l < D.N) :
    gridCross D.z (p ∘ D.z) l m = block D.z p p forward l m := by
  have ha := (reciprocals hl).2.le
  have hb := separated hm hl
  have hc := (reciprocals (hm.trans hl)).2.le
  unfold gridCross cellLeft cellRight crossSource
  rw [cross_integral ha hb hc]
  simp only [cross,block,forward,Function.comp_apply,max_eq_left (sub_nonneg.mpr hb),
    max_eq_left (sub_nonneg.mpr (ha.trans hb)),max_eq_left (sub_nonneg.mpr (hb.trans hc)),
    max_eq_left (sub_nonneg.mpr (ha.trans (hb.trans hc)))]
  ring

theorem upper_block (p : ℝ → ℝ) (hl : l < m) (hm : m < D.N) :
    block D.z p p forward l m = 0 := by
  have ha := (reciprocals hm).2.le
  have hb := separated hl hm
  have hc := (reciprocals (hl.trans hm)).2.le
  simp only [block,forward,max_eq_right (sub_nonpos.mpr hb),
    max_eq_right (sub_nonpos.mpr (ha.trans hb)),max_eq_right (sub_nonpos.mpr (hb.trans hc)),
    max_eq_right (sub_nonpos.mpr (ha.trans (hb.trans hc))),sub_self,zero_sub,neg_add_cancel,mul_zero]

theorem reflect_block (p q : ℝ → ℝ) (hl : l < D.N) (hm : m < D.N) :
    gridReflect D.z (p ∘ D.z) (q ∘ D.z) l m = block D.z p q reflected l m := by
  obtain ⟨ha,hb⟩ := reciprocals hl
  obtain ⟨hc,hd⟩ := reciprocals hm
  unfold gridReflect cellLeft cellRight reflectionSource
  rw [reflection_integral ha (ha.trans hb) hc hd.le]
  simp only [reflection,block,reflected,Function.comp_apply]
  ring
end Ends

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail

#print axioms Ends.diag_block
#print axioms Ends.cross_block
#print axioms Ends.upper_block
#print axioms Ends.reflect_block
