import TwelveFibres
import TwelveQuadratic

namespace Global366.Twelve
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset Real NumberField Polynomial IntermediateField Module
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {E : Type} [Field E] [NumberField E] {Z u : E} {a : ℕ} {p : Nat.Primes}
variable {K : Type} [Field K] [Algebra ℚ K] [IsAlgClosed K] [CharZero K]

omit [CharZero K] in
theorem oct_shift (ha : 2^60 ≤ a) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) (z : K) :
    ∏ σ : E →ₐ[ℚ] K, (z - σ (u^3)) =
      oct (a:K) z ^ finrank ℚ⟮u^3⟯ E := by
  have hA : -(a:ℤ) ≤ -(2^60) := neg_le_neg (by exact_mod_cast ha)
  rw [shift_prod,octic_minpoly hA hu]
  simp [Orbit93.P,oct]

theorem seven_prod (ha : 2^60 ≤ a) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0) :
    ∏ σ : E →ₐ[ℚ] K, σ (sevenForm (u^3)) = (R a:K) ^ finrank ℚ⟮u^3⟯ E := by
  obtain ⟨h,hh⟩ := IsAlgClosed.exists_pow_nat_eq (-3:K) (by decide : 0 < 2)
  have he (σ : E →ₐ[ℚ] K) :
      σ (sevenForm (u^3)) = 343 * (root h - σ (u^3)) * (root (-h) - σ (u^3)) := by
    rw [← quad_split hh]
    simp [sevenForm,map_ofNat]
  have hA : -(a:ℤ) ≤ -(2^60) := neg_le_neg (by exact_mod_cast ha)
  simp only [he,prod_mul_distrib,prod_const,card_univ,AlgHom.card,oct_shift ha hu]
  rw [octic_tower hA hu,pow_mul,← mul_pow,← mul_pow,oct_resultant hh]

theorem seven_mean (ha : 2^60 ≤ a) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    (p : Nat.Primes) :
    placeMean p (sevenForm (u^3)) = -(((R a).factorization p.val:ℝ) / 8 * log p.val) := by
  have hA : -(a:ℤ) ≤ -(2^60) := neg_le_neg (by exact_mod_cast ha)
  have hp : (∏ σ : E →ₐ[ℚ] ℂ_[p], ‖σ (sevenForm (u^3))‖) =
      ‖(R a:ℂ_[p])‖ ^ finrank ℚ⟮u^3⟯ E := by rw [← norm_prod,seven_prod ha hu,norm_pow]
  have hr : 0 < ‖(R a:ℂ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast (R_pos a).ne')
  have hn (σ : E →ₐ[ℚ] ℂ_[p]) (_ : σ ∈ univ) : ‖σ (sevenForm (u^3))‖ ≠ 0 :=
    (prod_ne_zero_iff.mp
      (show (∏ τ : E →ₐ[ℚ] ℂ_[p], ‖τ (sevenForm (u^3))‖) ≠ 0 by rw [hp]; positivity))
      σ (mem_univ σ)
  have hl := congrArg log hp
  rw [log_prod hn,log_pow,cost_log_nat p (R_pos a)] at hl
  rw [placeMean_eq,div_eq_iff (by exact_mod_cast (finrank_pos (R:=ℚ) (M:=E)).ne'),
    hl,octic_tower hA hu]
  push_cast
  ring

end
end Global366.Twelve
open Global366.Twelve
#print axioms oct_shift
#print axioms seven_prod
#print axioms seven_mean
