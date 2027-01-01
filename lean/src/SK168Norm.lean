import SK168Dual
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Read366 TrivSqZeroExt
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5600
variable {p : Nat.Primes} {F : Fontaine p}
open Lift93
variable (A : LiftAction F) (j : ℕ)

theorem LiftAction.fst_move (z : DualNumber ℂ_[p]) :
    fst (A.onDual j z) = A.g (fst z) := by
  obtain ⟨x,rfl⟩ := loc_surj F j z
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (p.val : F.A) x
  have he : loc F j x * (p.val : DualNumber ℂ_[p]) ^ n = F.dual (F.frob j a) := by
    rw [← shifted_apply,← loc_incl,Lift93.incl,← ha,map_mul,map_pow,map_natCast,map_natCast]
  have hv := congrArg fst he
  have hw := congrArg fst (congrArg (A.onDual j) he)
  simp only [map_mul,map_pow,map_natCast,A.on_shifted,fst_mul,fst_pow,fst_natCast,
    F.fst_dual,← Fontaine.atShift_apply,A.shift] at hw hv
  rw [← hv,map_mul,map_pow,map_natCast] at hw
  exact mul_right_cancel₀ (pow_ne_zero _ (show (p.val : ℂ_[p]) ≠ 0 by exact_mod_cast p.prop.ne_zero)) hw

/-- Only the algebraic constants are needed, so uniqueness of the
separable lift suffices. -/
theorem LiftAction.algebraic {s : ℂ_[p]} (hs : IsAlgebraic ℚ s) :
    A.onDual j (inl s) = inl (A.g s) := by
  let m : ℂ_[p] →+* DualNumber ℂ_[p] :=
    (A.onDual j).comp (inlHom _ _)
  have h : A.onDual j (inl s) = inl (fst (A.onDual j (inl s))) :=
    image_algebraic m hs
  rw [A.fst_move,fst_inl] at h
  exact h

theorem LiftAction.xi_norm :
    ‖snd (A.onDual j (shifted F j (F.ξ j)))‖ = 1 := by
  obtain ⟨u,hu⟩ := A.xi_assoc j
  have h : ‖F.atShift j (u : F.A)‖ = 1 := by
    apply le_antisymm (F.norm_atShift_le ..)
    have hm := F.norm_atShift_le j (↑u⁻¹)
    have hz := mul_le_mul_of_nonneg_left hm (norm_nonneg (F.atShift j (↑u)))
    rwa [← norm_mul,← map_mul,Units.mul_inv,map_one,norm_one,mul_one] at hz
  rw [shifted_apply,A.on_shifted,← hu,← shifted_apply,map_mul,DualNumber.snd_mul,
    Lift93.first,Lift93.first,second_xi,F.atShift_ξ,zero_mul,zero_add,
    neg_one_mul,norm_neg,h]

theorem LiftAction.snd_move (z : DualNumber ℂ_[p]) (h : fst z = 0) :
    ‖snd (A.onDual j z)‖ = ‖snd z‖ := by
  have he : z = shifted F j (F.ξ j) * inl (-snd z) := by
    apply TrivSqZeroExt.ext
    · rw [fst_mul,Lift93.first,F.atShift_ξ,zero_mul,h]
    · rw [DualNumber.snd_mul,snd_inl,fst_inl,second_xi,mul_zero,zero_add,neg_one_mul,neg_neg]
  conv_lhs => rw [he,map_mul,DualNumber.snd_mul,A.fst_move,Lift93.first,F.atShift_ξ,
    map_zero,zero_mul,zero_add,A.fst_move,fst_inl,norm_mul,A.xi_norm,one_mul,A.norm,norm_neg]

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.LiftAction.fst_move
#print axioms Global366.SlotEnergy.LiftAction.algebraic
#print axioms Global366.SlotEnergy.LiftAction.xi_norm
#print axioms Global366.SlotEnergy.LiftAction.snd_move
