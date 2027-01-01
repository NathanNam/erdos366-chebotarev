import JetDense

/-! The least valuation of a nonzero Teichmüller annihilator
for one cyclic layer. This is a single-module invariant in units of
ord(p) = 1. Additivity over extensions is neither asserted nor used. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} (F : Fontaine p)


def annValues (M : Type*) [AddCommGroup M] [Module F.A M] : Set ℝ :=
  {t | ∃ a ∈ F.T, a ≠ 0 ∧ (∀ v : M, a • v = 0) ∧ ord p (F.θ a) = t}

def threshold (M : Type*) [AddCommGroup M] [Module F.A M] : ℝ :=
  sInf (annValues F M)

theorem threshold_congr {M N : Type*} [AddCommGroup M] [Module F.A M]
    [AddCommGroup N] [Module F.A N] (e : M ≃ₗ[F.A] N) :
    threshold F M = threshold F N := by
  apply congrArg sInf
  ext t
  constructor
  · rintro ⟨a,ha,hne,hb,h⟩
    refine ⟨a,ha,hne,?_,h⟩
    intro v
    obtain ⟨u,rfl⟩ := e.surjective v
    rw [← map_smul,hb,map_zero]
  · rintro ⟨a,ha,hne,hb,h⟩
    refine ⟨a,ha,hne,?_,h⟩
    intro u
    apply e.injective
    rw [map_smul,hb,map_zero]

theorem weight_atShift (s : ℕ) {a : F.A} (ha : a ∈ F.T) :
    ord p (F.θ a) = 1 / (p.val:ℝ)^s * ord p (F.atShift s a) := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
  rw [F.atShift_T s ha,ord,ord,norm_pow,Real.log_pow,Nat.cast_pow]
  rw [← mul_neg, mul_div_assoc, ← mul_assoc,one_div,inv_mul_cancel₀ (by positivity), one_mul]

theorem ann_least (M : Type*) [AddCommGroup M] [Module F.A M] (s : ℕ)
    {z : ℂ_[p]} (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1)
    (h : ∀ a ∈ F.T, a ≠ 0 → ((∀ v : M, a • v = 0) ↔ ‖F.atShift s a‖ ≤ ‖z‖)) :
    IsLeast (annValues F M) (1 / (p.val:ℝ)^s * ord p z) := by
  constructor
  · have he := F.br_spec s hz1
    have hn : F.br s z ≠ 0 := fun e => hz (he.symm.trans (by rw [e,map_zero]))
    refine ⟨F.br s z,F.br_mem ..,hn,(h _ (F.br_mem ..) hn).mpr ?_,?_⟩
    · rw [he]
    · rw [weight_atShift F s (F.br_mem ..),he]
  · rintro _ ⟨a,ha,hne,hann,rfl⟩
    rw [weight_atShift F s ha]
    have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.prop.one_lt
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (Real.log_pos hp).le
    exact neg_le_neg (Real.log_le_log (norm_pos_iff.mpr (F.atShift_T_ne s ha hne))
      ((h a ha hne).mp hann))

theorem threshold_eq (M : Type*) [AddCommGroup M] [Module F.A M] (s : ℕ)
    {z : ℂ_[p]} (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1)
    (h : ∀ a ∈ F.T, a ≠ 0 → ((∀ v : M, a • v = 0) ↔ ‖F.atShift s a‖ ≤ ‖z‖)) :
    threshold F M = 1 / (p.val:ℝ)^s * ord p z :=
  (ann_least F M s hz hz1 h).csInf_eq

end
end Global366.Jet

#print axioms Global366.Jet.threshold_congr
#print axioms Global366.Jet.weight_atShift
#print axioms Global366.Jet.ann_least
#check Global366.Jet.threshold_eq
#print axioms Global366.Jet.threshold_eq
