import JetRefineCyclic

/-! Produce a finite cyclic filtration for the scaled layer. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {p : Nat.Primes} (F : Fontaine p)

open OAI.NumberTheory.Transcendence.Arith.Local

theorem refine_scaled (M : Type) [AddCommGroup M] [Module F.A M] (g : M)
    (s : ℕ) {z : ℂ_[p]} (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1)
    (hgen : ∀ x : M, ∃ a ∈ F.T, a • g = x)
    (hkill : ∀ a ∈ F.T, a ≠ 0 → (a • g = 0 ↔ ‖F.atShift s a‖ ≤ ‖z‖))
    (hp : (p.val : F.A) • g = F.br s (p.val : ℂ_[p]) • g) :
    Refined F M (1 / (p.val:ℝ)^s * ord p z) := by
  have e := F.br_spec s (norm_p_lt_one p ℂ_[p]).le
  have hb : F.br s (p.val:ℂ_[p]) ≠ 0 := by
    intro h
    rw [h,map_zero] at e
    exact (norm_pos_iff.mp (Fontaine.normP_pos p)) e.symm
  have hpos : 0 < ord p (F.θ (F.br s (p.val:ℂ_[p]))) := by
    have hp' : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
    rw [weight_atShift F s (F.br_mem ..),e]
    refine mul_pos (by positivity) ?_
    exact div_pos (neg_pos.mpr (Real.log_neg (Fontaine.normP_pos p) (norm_p_lt_one p _)))
      (Real.log_pos (by exact_mod_cast p.prop.one_lt))
  refine refine_cyclic F M g hgen ?_ ?_ _ (F.br_mem ..) hb hpos hp
  · intro a ha hn
    have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
    have hv : VExact p.val z (ord p z) := VExact.of_log hz
    have hu : VExact p.val (F.atShift s a) (ord p (F.atShift s a)) :=
      VExact.of_log (F.atShift_T_ne s ha hn)
    rw [hkill a ha hn,weight_atShift F s ha,mul_le_mul_iff_right₀ (by positivity),hv]
    exact hu.bound_iff
  · have he := F.br_spec s hz1
    refine ⟨F.br s z,F.br_mem ..,fun e => hz (he.symm.trans (by rw [e,map_zero])),?_⟩
    rw [weight_atShift F s (F.br_mem ..),he]

end
end Global366.Jet


#check Global366.Jet.refine_scaled
#print axioms Global366.Jet.refine_scaled
