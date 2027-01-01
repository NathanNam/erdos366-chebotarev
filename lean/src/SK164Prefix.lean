import SK164Field
import SK164Log
import SK164Uniform
import SK164Fibres
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Prime Finset MeasureTheory Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- Prefix estimate at one label with the class-size normalization
cancelled. It already applies on the whole domain t ≥ 2. -/
theorem old_one_log (h : ExceptionalField E) (σ : Gal(E/ℚ)) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ t : ℝ, 2 ≤ t →
      |logSum {σ} t - (1 / (Module.finrank ℚ E : ℝ)) * t| ≤
        B * (t * Real.exp (-b * Real.sqrt (Real.log t))) := by
  obtain ⟨c,C,hc,hC,hh⟩ := old_field_count h σ
  obtain ⟨b,B,hb,hB,hp⟩ := old_log_exp (fun n => if oldClassPrime σ n then 1 else 0)
    (((oldClass σ).card : ℝ) / Module.finrank ℚ E) c C hc hC hh
  have hk := oldClass_pos σ
  refine ⟨b,B / ((oldClass σ).card : ℝ),hb,div_pos hB hk,fun t ht => ?_⟩
  have hm : ((oldClass σ).card / (Module.finrank ℚ E : ℝ) * t) /
      ((oldClass σ).card : ℝ) = (1 / (Module.finrank ℚ E : ℝ)) * t := by
    rw [div_mul_eq_mul_div,div_right_comm,mul_div_cancel_left₀ _ hk.ne']
    ring
  rw [old_log_term,← hm,← sub_div,abs_div,abs_of_pos hk]
  conv_rhs => rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hp t ht) hk.le

/-- Finite uniformization over the labels, followed by the sum over
each S. The same constants also work for the empty subset. -/
theorem old_all_log (h : ExceptionalField E) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ (S : Finset (Gal(E/ℚ))) (t : ℝ), 2 ≤ t →
      |logSum S t - ((S.card:ℝ) / Module.finrank ℚ E) * t| ≤
        B * (t * Real.exp (-b * Real.sqrt (Real.log t))) := by
  let P := fun (σ : Gal(E/ℚ)) (c C : ℝ) => ∀ t : ℝ, 2 ≤ t →
    |logSum {σ} t - (1 / (Module.finrank ℚ E : ℝ)) * t| ≤
      C * (t * Real.exp (-c * Real.sqrt (Real.log t)))
  obtain ⟨c,C,hc,hC,hs⟩ := old_uniform P
    (fun _ _ _ _ _ _ hx hy hz hp t ht =>
      (hp t ht).trans (old_rate_mono hx hy hz (by linarith))) (old_one_log h)
  have hu : 0 < (Fintype.card (Gal(E/ℚ)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨c,(Fintype.card (Gal(E/ℚ)) : ℝ) * C,hc,mul_pos hu hC,?_⟩
  intro S t ht
  have ht0 : 0 < t := by linarith
  have hmain : (∑ _σ ∈ S, (1 / (Module.finrank ℚ E : ℝ)) * t) =
      ((S.card:ℝ) / Module.finrank ℚ E) * t := by
    rw [sum_const,nsmul_eq_mul]
    ring
  rw [old_log_add,← hmain,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s := S) fun σ _ => hs σ t ht).trans
  rw [sum_const,nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ S)) (by positivity)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_one_log
#print axioms Erdos366.Skeleton.Neutral.old_all_log
