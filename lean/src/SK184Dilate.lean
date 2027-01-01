import SK184Family
import SK184CoverDef

/- Adapted from OAI/NumberTheory/Beal/NeutralSubstitution/Periods.lean.
The selector is restricted to admissible primes. Distinct conjugates
can use unrelated sets of bands with their own bounded gaps. -/
namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open Real Filter
open scoped Topology Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
/-- Scaling logarithms by the field degree enlarges the period to
e log p. Every lifting exponent is then a multiple of e. -/
theorem dilate184 {p : Nat.Primes} {e : ℕ} (he : 0 < e) {g : ℝ} (hg : 0 < g)
    {ι : Type} {t : ι → ℝ}
    (h : Covers p (fun i => logBand (div_pos hg (Nat.cast_pos.mpr he)) (t i))) :
    CoversOrbit184 p e (fun i => logBand hg (e * t i)) := by
  intro u hu
  have he' : 0 < (e:ℝ) := Nat.cast_pos.mpr he
  obtain ⟨i,n,hn⟩ := h _ (exp_pos (log u / e))
  have h₁ := mul_pos (zpow_pos (prime_pos p) n) (exp_pos (log u / e))
  have h₂ := mul_pos (zpow_pos (prime_pos p) (n * (e:ℤ))) hu
  refine ⟨i,n,?_⟩
  rw [Band.mem_iff,logBand_lo,logBand_hi,← exp_add,← le_log_iff_exp_le h₁,
    ← log_lt_iff_lt_exp h₁,log_mul (zpow_pos (prime_pos p) n).ne' (exp_pos _).ne',
    log_zpow,log_exp] at hn
  rw [Band.mem_iff,logBand_lo,logBand_hi,← exp_add,← le_log_iff_exp_le h₂,
    ← log_lt_iff_lt_exp h₂,log_mul (zpow_pos (prime_pos p) _).ne' hu.ne',
    log_zpow,Int.cast_mul,Int.cast_natCast]
  have hl := mul_le_mul_of_nonneg_left hn.1 he'.le
  have hr := mul_lt_mul_of_pos_left hn.2 he'
  simp only [mul_add,mul_div_cancel₀ _ he'.ne'] at hl hr
  constructor <;> linarith only [hl,hr]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.dilate184
