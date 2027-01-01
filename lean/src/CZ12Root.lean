import CW11Choose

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
/-- A split singleton has absolute norm exactly p, even after replacing
the chosen generator by an associate. -/
theorem norm_single {v : PPlace E p} {g : Gal(E/ℚ)} {m : Multiplier E}
    (sp : Split E p) (gen : Generates v {g} m) :
    (Algebra.norm ℤ m.value).natAbs = p := by
  have hn := Erdos366.SplitDigits.size sp gen
  rw [Finset.card_singleton, pow_one, ← Nat.card_eq_fintype_card] at hn
  rw [← Ideal.absNorm_span_singleton]
  exact hn

def center (E : Type) [Field E] [NumberField E] (p : ℕ) : ℝ :=
  log p / Module.finrank ℚ E

theorem root_round (E : Type) [Field E] [NumberField E] (hp : 0 < p) :
    ∃ k : ℕ, 0 < k ∧ p ≤ k ^ Module.finrank ℚ E ∧ (k : ℝ) ≤ 2 * exp (center E p) := by
  have hd : (0:ℝ) < Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hx : 1 ≤ exp (center E p) :=
    Real.one_le_exp_iff.mpr (div_nonneg (log_nonneg hp') hd.le)
  have h := Nat.le_ceil (exp (center E p))
  refine ⟨⌈exp (center E p)⌉₊,by exact_mod_cast (hx.trans h),?_,?_⟩
  · have hpow := pow_le_pow_left₀ (exp_pos _).le h (Module.finrank ℚ E)
    rw [← Real.exp_nat_mul, center, mul_div_cancel₀ _ hd.ne', exp_log (by linarith only [hp'])] at hpow
    exact_mod_cast hpow
  · linarith only [hx, Nat.ceil_lt_add_one (exp_pos (center E p)).le]

theorem small_norm {k : ℕ} (a : 𝓞 E) (hk : 0 < k)
    (h : (Algebra.norm ℤ a).natAbs ≤ k ^ Module.finrank ℚ E) :
    mixedEmbedding.norm (mixedEmbedding E ((a : E) / k)) ≤ 1 := by
  rw [mixedEmbedding.norm_eq_norm, div_eq_mul_inv, map_mul, Algebra.norm_inv,
    Algebra.norm_natCast, ← Algebra.coe_norm_int, ← div_eq_mul_inv,
    abs_div, abs_of_pos (pow_pos (by exact_mod_cast hk : (0:ℚ) < k) _)]
  have he : |Algebra.norm ℤ a| ≤ (k : ℤ) ^ Module.finrank ℚ E := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  have hq : |(Algebra.norm ℤ a : ℚ)| / ((k:ℚ)^Module.finrank ℚ E) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast he)
  exact_mod_cast hq

end
end Erdos366.RunFactors
