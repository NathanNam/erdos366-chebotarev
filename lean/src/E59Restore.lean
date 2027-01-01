import L211Newton

namespace Erdos366.Empirical

open OAI.NumberTheory.Transcendence.Arith
open Erdos366.Prices.Laws
open MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
local notation "Qbar" => AlgebraicClosure ℚ

/-- Restoring unrestricted local values in Spectral 4655–4660.
The pointwise loss e is charged only to the mass of the selected events. -/
theorem restore {ρ : PairLaws Qbar} {t : ℝ} (ht : 0 < t) (I : Finset (FinPlace ℚ))
    (E : ∀ v, Set (LocalPair Qbar v t))
    (f g : ∀ v : FinPlace ℚ, LocalPair Qbar v t → ℝ)
    (hf : ∀ v, Integrable (f v) (induced ρ ht v : Measure (LocalPair Qbar v t)))
    (hg : ∀ v, Integrable (g v) (induced ρ ht v : Measure (LocalPair Qbar v t)))
    {k : ℕ} (hk : 0 < k) {e B : ℝ} (hle : ∀ v q, f v q ≤ g v q / k + e)
    (h : (∑ v ∈ I, ∫ q in E v, g v q ∂(induced ρ ht v : Measure (LocalPair Qbar v t))) ≤ B) :
    (∑ v ∈ I, ∫ q in E v, f v q ∂(induced ρ ht v : Measure (LocalPair Qbar v t))) ≤
      B / k + (∑ v ∈ I, (induced ρ ht v : Measure (LocalPair Qbar v t)).real (E v)) * e := by
  refine le_trans ?_ (add_le_add_left (div_le_div_of_nonneg_right h
    (Nat.cast_pos.mpr hk).le) _)
  rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hg' := ((hg v).restrict (s := E v)).div_const (k : ℝ)
  refine (integral_mono ((hf v).restrict (s := E v)) (hg'.add (integrable_const e))
    (fun q => hle v q)).trans_eq ?_
  simp only [Pi.add_apply, integral_add hg' (integrable_const e),
    integral_div, setIntegral_const, smul_eq_mul]

end
end Erdos366.Empirical
