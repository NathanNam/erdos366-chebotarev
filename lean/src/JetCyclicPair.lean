import JetCyclic
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! Evaluate the intrinsic annihilator threshold on actual cyclic quotients
by the shifted kernel generator and a nonzero residue. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} (F : Fontaine p)


variable {S : Type} [CommRing S]

theorem pair_mem (P : Point p S) (a b : S) (hb : P.θ b ≠ 0) :
    a ∈ Ideal.span ({P.ξ,b} : Set S) ↔ ‖P.θ a‖ ≤ ‖P.θ b‖ := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨u,v,rfl⟩
    have h := (P.ker P.ξ).mpr (dvd_refl _)
    rw [map_add,map_mul,h,mul_zero,zero_add,map_mul,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (P.small v)
  · intro ha
    obtain ⟨v,hv⟩ := P.lift (P.θ a / P.θ b)
      (by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hb)).mpr ha)
    obtain ⟨u,hu⟩ := (P.ker (a-v*b)).mp (by
      rw [map_sub,map_mul,hv,div_mul_cancel₀ _ hb,sub_self])
    exact ⟨u,v,by rw [mul_comm u,← hu,sub_add_cancel]⟩

theorem ideal_ann_iff (I : Ideal S) (a : S) :
    (∀ v : S ⧸ I, a • v = 0) ↔ a ∈ I := by
  constructor
  · intro h
    have h' := h (I.mkQ 1)
    rw [← map_smul,smul_eq_mul,mul_one] at h'
    exact (Submodule.Quotient.mk_eq_zero _).mp h'
  · intro ha v
    obtain ⟨v,rfl⟩ := I.mkQ_surjective v
    rw [← map_smul,smul_eq_mul,mul_comm]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (I.mul_mem_left v ha)

theorem threshold_pair (s : ℕ) (b : F.A) (hb : F.atShift s b ≠ 0) :
    threshold F (F.A ⧸ Ideal.span ({F.ξ s,b} : Set F.A)) =
      1 / (p.val:ℝ)^s * ord p (F.atShift s b) := by
  apply threshold_eq F _ s hb (F.norm_atShift_le s b)
  intro a _ _
  exact (ideal_ann_iff _ _).trans (pair_mem (Point.base F s) a b hb)

end
end Global366.Jet


#print axioms Global366.Jet.pair_mem
#print axioms Global366.Jet.ideal_ann_iff
#check Global366.Jet.threshold_pair
#print axioms Global366.Jet.threshold_pair
