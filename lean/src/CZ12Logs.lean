import CZ12Associate

namespace Erdos366.RunFactors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.DigitPrice Erdos366.BatchGate Erdos366.DigitLifts
variable {E : Type} [Field E] [NumberField E] {p : ℕ}

open Real
/-- The deviations from the central logarithm sum to zero. -/
theorem sum_center [IsGalois ℚ E] {m : Multiplier E}
    (hn : (Algebra.norm ℤ m.value).natAbs = p) (σ : E →+* ℂ) :
    (∑ t : Gal(E/ℚ), log ‖σ (t (m.value : E))‖) =
      (Module.finrank ℚ E : ℝ) * center E p := by
  have hz (t : Gal(E/ℚ)) (_ : t ∈ Finset.univ) : ‖σ (t (m.value : E))‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr
      ((map_ne_zero_iff t t.injective).mpr (RingOfIntegers.coe_ne_zero_iff.mpr m.ne)))
  have hd : (0:ℝ) < Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have h : |(Algebra.norm ℤ m.value : ℝ)| = p := by
    have h' : |Algebra.norm ℤ m.value| = (p:ℤ) := by rw [← Int.natCast_natAbs,hn]
    exact_mod_cast h'
  rw [← Real.log_prod hz, ← norm_prod, ← map_prod, orbit_product, map_intCast,
    Complex.norm_intCast, h, center, mul_div_cancel₀ _ hd.ne']

/-- Control each summand on both sides by bounding the total of the
nonnegative deficits from a common upper bound. -/
theorem center_error [IsGalois ℚ E] {m : Multiplier E}
    (hn : (Algebra.norm ℤ m.value).natAbs = p)
    (hi : ∀ σ : E →+* ℂ, log ‖σ m.value‖ ≤ center E p + budget E)
    (σ : E →+* ℂ) :
    |log ‖σ m.value‖ - center E p| ≤ (Module.finrank ℚ E:ℝ) * budget E := by
  let f (t : Gal(E/ℚ)) := center E p + budget E - log ‖σ (t (m.value : E))‖
  have nonneg (t : Gal(E/ℚ)) (_ : t ∈ Finset.univ) : 0 ≤ f t :=
    sub_nonneg.mpr (hi (σ.comp t.toRingHom))
  have sum : ∑ t, f t = (Module.finrank ℚ E:ℝ) * budget E := by
    unfold f
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank,nsmul_eq_mul,sum_center hn]
    ring
  have hb := (Finset.single_le_sum nonneg (Finset.mem_univ 1)).trans_eq sum
  change center E p + budget E - log ‖σ m.value‖ ≤ _ at hb
  have hle : budget E ≤ (Module.finrank ℚ E:ℝ) * budget E :=
    le_mul_of_one_le_left (budget_nonneg E) (by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ E))
  exact abs_le.mpr ⟨by linarith only [hb,budget_nonneg E],by linarith only [hle,hi σ]⟩

end
end Erdos366.RunFactors
