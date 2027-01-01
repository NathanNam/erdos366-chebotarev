import OrientRule
import Mathlib.RingTheory.RootsOfUnity.Lemmas

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {p : Nat.Primes}

/-- The p-adic order of the distance to 1 of a primitive p-th root
is at most the reciprocal of the number of nonzero labels. -/
theorem special_root_bound {w : ℂ_[p]} (hw : IsPrimitiveRoot w p.val) :
    ord p (w - 1) ≤ 1 / ((p.val:ℝ)-1) := by
  have hf : IsOfFinOrder w := isOfFinOrder_iff_pow_eq_one.mpr ⟨p.val,p.prop.pos,hw.pow_eq_one⟩
  have hstep (k : ℕ) : ‖w^k - 1‖ ≤ ‖w - 1‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,show w^k * w - 1 = (w^k - 1) * w + (w - 1) by ring]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      rw [norm_mul,hf.norm_eq_one,mul_one]
      exact max_le ih le_rfl
  have hp : (p.val - 1) + 1 = p.val := Nat.sub_add_cancel p.prop.one_lt.le
  have hm : IsPrimitiveRoot w (p.val - 1 + 1) := by rw [hp]; exact hw
  have he : ∏ k ∈ range (p.val-1), (1 - w^(k+1)) = (p.val:ℂ_[p]) := by
    rw [hm.prod_one_sub_pow_eq_order,← Nat.cast_add_one,hp]
  have hb : ‖(p.val:ℂ_[p])‖ ≤ ‖w - 1‖^(p.val-1) := by
    rw [← he,norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => by
      rw [norm_sub_rev]; exact hstep (k+1) : ∀ k ∈ range (p.val-1),
        ‖1 - w^(k+1)‖ ≤ ‖w - 1‖)).trans_eq (by rw [prod_const,card_range])
  have hn : (p.val:ℂ_[p]) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have hl := Real.log_le_log (norm_pos_iff.mpr hn) hb
  rw [cp_norm_p,Real.log_inv,Real.log_pow,Nat.cast_sub p.prop.one_lt.le,Nat.cast_one] at hl
  rw [ord,div_le_div_iff₀ (Real.log_pos (Read366.pgt p)) (sub_pos.mpr (Read366.pgt p))]
  linarith

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail

#print axioms special_root_bound
