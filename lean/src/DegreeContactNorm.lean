import DegreeNorm

/-! The two translations of the irreducible octic have identical
constant term. Their normalized logarithmic norms are therefore equal. -/
namespace Global366
open Read366 Finset Real Polynomial IntermediateField Module
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {u z w : E} {a : ℕ}

def meanLog (z : E) := (∑ τ : E →ₐ[ℚ] ℂ, log ‖τ z‖) / (finrank ℚ E : ℝ)

theorem meanLog_mul (hz : z ≠ 0) (hw : w ≠ 0) : meanLog (z*w) = meanLog z + meanLog w := by
  have he (τ : E →ₐ[ℚ] ℂ) : log ‖τ (z*w)‖ = log ‖τ z‖ + log ‖τ w‖ := by
    rw [map_mul,norm_mul,log_mul (norm_ne_zero_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr hz))
      (norm_ne_zero_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr hw))]
  simp only [meanLog,he,sum_add_distrib,add_div]

theorem meanLog_neg (z : E) : meanLog (-z) = meanLog z := by
  simp [meanLog]

private theorem shift_data (ha : 2^60 ≤ a) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    {t : ℚ} (ht : t=1 ∨ t= -1) :
    (minpoly ℚ (u^3 + algebraMap ℚ E t)).natDegree = 8 ∧
    (minpoly ℚ (u^3 + algebraMap ℚ E t)).coeff 0 = 64 * (a:ℚ) := by
  have hA : -(a:ℤ) ≤ -(2^60) := neg_le_neg (by exact_mod_cast ha)
  rw [minpoly.add_algebraMap, octic_minpoly hA hu]
  constructor
  · rw [natDegree_comp,natDegree_X_sub_C,mul_one,(Orbit93.monic_P _).natDegree_map _,
      Orbit93.degree_P]
  · rw [coeff_zero_eq_eval_zero,eval_comp]
    rcases ht with rfl|rfl <;> norm_num [Orbit93.P] <;> ring

theorem shift_mean (ha : 2^60 ≤ a) (hu : FullPoly ((-(a:ℤ):ℤ):E) u = 0)
    {t : ℚ} (ht : t=1 ∨ t= -1) :
    meanLog (u^3 + algebraMap ℚ E t) = (log a + 6*log 2)/8 := by
  let r := u^3 + algebraMap ℚ E t
  have hpos : 0 < a := by omega
  obtain ⟨hd,hc⟩ := shift_data ha hu ht
  have hm := minpoly.monic (IsIntegral.of_finite ℚ r)
  have he : finrank ℚ E = 8 * finrank ℚ⟮r⟯ E := by
    rw [← finrank_mul_finrank ℚ ℚ⟮r⟯ E,adjoin.finrank (IsIntegral.of_finite ℚ _),hd]
  have hp : (∏ τ : E →ₐ[ℚ] ℂ, ‖τ r‖) = (64*(a:ℝ))^finrank ℚ⟮r⟯ E := by
    rw [← norm_prod,← Algebra.norm_eq_prod_embeddings,
      Algebra.norm_eq_prod_roots ℂ (IsAlgClosed.splits _),norm_pow]
    congr 1
    have hh := (IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic
      (hm.map (algebraMap ℚ ℂ))
    rw [coeff_map,hc,hm.natDegree_map _,hd] at hh
    norm_num [map_ofNat] at hh
    rw [aroots_def,← hh]
    simp
  have hn (τ : E →ₐ[ℚ] ℂ) (_ : τ ∈ univ) : ‖τ r‖ ≠ 0 :=
    (prod_ne_zero_iff.mp (show (∏ τ : E →ₐ[ℚ] ℂ, ‖τ r‖) ≠ 0 by rw [hp]; positivity))
      τ (mem_univ τ)
  have hl := congrArg log hp
  rw [log_prod hn,log_pow,log_mul (by norm_num) (by positivity),
    show (64:ℝ)=2^6 by norm_num,log_pow] at hl
  rw [meanLog,div_eq_iff (by exact_mod_cast (finrank_pos (R:=ℚ) (M:=E)).ne'),hl,he]
  push_cast
  ring

theorem discriminator_mean {Z : E} (hz : Z^2+Z+1=0) :
    meanLog ((2*Z+1)^3) = 3*log 3/2 := by
  have hs : (2*Z+1)^2 = -3 := by linear_combination 4*hz
  have he (τ : E →ₐ[ℚ] ℂ) : log ‖τ ((2*Z+1)^3)‖ = 3*log 3/2 := by
    have h : ‖τ (2*Z+1)‖^2 = 3 := by rw [← norm_pow,← map_pow,hs]; simp [map_ofNat]
    have hl := congrArg log h
    rw [log_pow] at hl
    rw [map_pow,norm_pow,log_pow]
    push_cast at *
    linarith only [hl]
  simp only [meanLog,he,sum_const,card_univ,AlgHom.card,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (finrank_pos (R:=ℚ) (M:=E)).ne')

end
end Global366
#print axioms Global366.shift_mean
#print axioms Global366.discriminator_mean
