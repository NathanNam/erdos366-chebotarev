import L63SlotShift
import JetRefineCyclic
import L62End

/-! Evaluation with a signed integral shift. -/
namespace Global366.Jet.L63
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
open OAI.NumberTheory.Transcendence.Arith.Local
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {p : Nat.Primes} (F : Fontaine p)

def evalA (s : ℤ) : F.A →+* ℂ_[p] :=
  F.θ.comp (signedFrob F s).toRingHom

theorem frob_pos_mem (n : ℕ) {a : F.A} (ha : a ∈ F.T) : F.frob n a ∈ F.T := by
  rw [F.frob_teich n ha]
  exact F.T.pow_mem ha _

theorem signed_mem (s : ℤ) {a : F.A} (ha : a ∈ F.T) : signedFrob F s a ∈ F.T := by
  unfold signedFrob
  split
  · exact frob_pos_mem F _ ha
  · exact F.frob_mem _ ha

theorem eval_ne (s : ℤ) {a : F.A} (ha : a ∈ F.T) (hne : a ≠ 0) :
    evalA F s a ≠ 0 :=
  mt (F.T_zero_of (signed_mem F s ha)) ((signedFrob F s).map_ne_zero_iff.mpr hne)

theorem lift_value (s : ℤ) (y : ℂ_[p]) (hy : ‖y‖ ≤ 1) :
    ∃ a ∈ F.T, evalA F s a = y := by
  refine ⟨(signedFrob F s).symm (F.bracket y),?_,?_⟩
  · unfold signedFrob
    split
    · exact F.frob_mem _ (F.bracket_mem _)
    · exact frob_pos_mem F _ (F.bracket_mem _)
  · change F.θ (signedFrob F s ((signedFrob F s).symm (F.bracket y))) = _
    rw [RingEquiv.apply_symm_apply, F.bracket_spec hy]

theorem shift_order (s : ℤ) {a : F.A} (ha : a ∈ F.T) :
    ord p (evalA F s a) = (p.val:ℝ)^s * ord p (F.θ a) := by
  have aux (n : ℕ) (b : F.A) (hb : b ∈ F.T) :
      ord p (F.θ (F.frob n b)) = (p.val:ℝ)^n * ord p (F.θ b) := by
    rw [F.frob_teich _ hb, map_pow, ord, ord, norm_pow, Real.log_pow, Nat.cast_pow,
      ← mul_neg, mul_div_assoc]
  change ord p (F.θ (signedFrob F s a)) = _
  unfold signedFrob
  split
  next hs =>
    rw [aux _ a ha, ← zpow_natCast, Int.toNat_of_nonneg hs]
  next hs =>
    have h := aux (-s).toNat _ (F.frob_mem (-s).toNat ha)
    rw [RingEquiv.apply_symm_apply, ← zpow_natCast, Int.toNat_of_nonneg (by omega),
      zpow_neg] at h
    have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
    rw [h, mul_inv_cancel_left₀ (by positivity)]

theorem ord_antitone {a b : ℂ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖a‖ ≤ ‖b‖ ↔ ord p b ≤ ord p a := by
  rw [ord,ord,div_le_div_iff_of_pos_right (L62.log_pos p),neg_le_neg_iff,
    Real.log_le_log_iff (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)]

theorem eval_le (s : ℤ) {a t : F.A} (ha : a ∈ F.T) (ha0 : a ≠ 0)
    (ht : t ∈ F.T) (ht0 : t ≠ 0) :
    ‖evalA F s a‖ ≤ ‖evalA F s t‖ ↔ ord p (F.θ t) ≤ ord p (F.θ a) := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
  rw [ord_antitone (eval_ne F s ha ha0) (eval_ne F s ht ht0),
    shift_order F s ht, shift_order F s ha, mul_le_mul_iff_right₀ (by positivity)]

theorem teich_dvd {t a : F.A} (ht : t ∈ F.T) (ht0 : t ≠ 0)
    (ha : a ∈ F.T) (ha0 : a ≠ 0) (h : ord p (F.θ t) ≤ ord p (F.θ a)) :
    t ∣ a :=
  F.T_dvd ht ha ((ord_antitone (mt (F.T_zero_of ha) ha0) (mt (F.T_zero_of ht) ht0)).mpr h)

end
end Global366.Jet.L63
