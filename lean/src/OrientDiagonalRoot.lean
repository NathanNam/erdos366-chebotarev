import OrientDiagonalPoint
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-! Primitive roots of prime order all lie at the same exact distance from 1. -/
namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {p : Nat.Primes} {N : ℕ} {i j : Fin N}

theorem root_pow_lipschitz {w : ℂ_[p]} (hw : w ^ p.val = 1) (k : ℕ) :
    ‖w ^ k - 1‖ ≤ ‖w - 1‖ := by
  have hf : IsOfFinOrder w := isOfFinOrder_iff_pow_eq_one.mpr ⟨p.val,p.prop.pos,hw⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,show w^k * w - 1 = (w^k-1)*w + (w-1) by ring]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_mul,hf.norm_eq_one,mul_one]
    exact max_le ih le_rfl

theorem root_step_eq {w : ℂ_[p]} (hw : IsPrimitiveRoot w p.val) {k : ℕ}
    (hk : 0 < k) (hk' : k < p.val) : ‖1 - w^k‖ = ‖w - 1‖ := by
  rw [norm_sub_rev]
  apply le_antisymm (root_pow_lipschitz hw.pow_eq_one k)
  have hc : k.Coprime p.val :=
    (p.prop.coprime_iff_not_dvd.mpr (fun h => hk'.not_ge (Nat.le_of_dvd hk h))).symm
  have hw' := hw.pow_of_coprime k hc
  obtain ⟨j,_,hj⟩ := hw'.eq_pow_of_pow_eq_one hw.pow_eq_one
  have ht := root_pow_lipschitz hw'.pow_eq_one j
  rw [hj] at ht
  exact ht

theorem root_exact_order {w : ℂ_[p]} (hw : IsPrimitiveRoot w p.val) :
    ord p (w - 1) = 1 / ((p.val:ℝ)-1) := by
  have hp : (p.val - 1) + 1 = p.val := Nat.sub_add_cancel p.prop.one_lt.le
  have hm : IsPrimitiveRoot w (p.val - 1 + 1) := by rw [hp]; exact hw
  have he : ∏ k ∈ range (p.val-1), (1 - w^(k+1)) = (p.val:ℂ_[p]) := by
    rw [hm.prod_one_sub_pow_eq_order,← Nat.cast_add_one,hp]
  have hn : ‖(p.val:ℂ_[p])‖ = ‖w - 1‖^(p.val-1) := by
    rw [← he,norm_prod]
    exact (prod_congr rfl fun k hk => root_step_eq hw (Nat.succ_pos k)
      (by have := mem_range.mp hk; omega)).trans (by rw [prod_const,card_range])
  have hl := congrArg Real.log hn
  rw [cp_norm_p,Real.log_inv,Real.log_pow,Nat.cast_sub p.prop.one_lt.le,Nat.cast_one] at hl
  rw [ord,div_eq_div_iff (Real.log_pos (Read366.pgt p)).ne' (sub_pos.mpr (Read366.pgt p)).ne']
  linarith

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms root_step_eq
#print axioms root_exact_order
