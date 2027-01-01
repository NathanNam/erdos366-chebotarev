import SK164Back
import SK164Unlog
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Prime Finset MeasureTheory Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- Only the singleton prefix part is needed in the reverse direction.
Its constants can be chosen separately for each label. -/
theorem old_field_converse
    (h : ∀ σ : Gal(E/ℚ), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ t : ℝ, 2 ≤ t → |logSum {σ} t - (1 / (Module.finrank ℚ E : ℝ)) * t| ≤
        C * (t * Real.exp (-c * Real.sqrt (Real.log t)))) :
    ExceptionalField E := by
  apply old_bare_iff.mp
  intro σ
  obtain ⟨c,C,hc,hC,hs⟩ := h σ
  exact old_unlog_exp (fun n => if oldClassPrime σ n then (1:ℝ) else 0)
    (((oldClass σ).card : ℝ) / Module.finrank ℚ E)
    c _ hc (mul_pos (oldClass_pos σ) hC) (old_log_back σ c C hs)

/-- For general Galois fields the two fixed-field statements are equivalent. -/
theorem windows96_iff_exceptional : Windows96 ↔ FixedExceptional := by
  refine ⟨?_,windows96_of_exceptional⟩
  intro h K _ _ _ hd
  obtain ⟨c,C,B,hc,hC,_,hs⟩ := h K hd
  apply old_field_converse
  intro σ
  exact ⟨c,C,hc,hC,by simpa only [card_singleton,Nat.cast_one] using (hs {σ}).1⟩

/-- The registered specialization has the corresponding converse over
totally imaginary Galois fields, with no appeal to a real field. -/
theorem spectral96_iff_exceptional : Spectral96 ↔ OldExceptional := by
  refine ⟨?_,spectral96_of_exceptional⟩
  intro h K _ _ _ hi
  let _ : IsTotallyComplex K := ⟨fun v => ⟨v.embedding, hi v.embedding, v.mk_embedding⟩⟩
  have hd : 1 < Module.finrank ℚ K := by
    have hp := Module.finrank_pos (R := ℚ) (M := K)
    have he := IsTotallyComplex.finrank K
    omega
  obtain ⟨c,C,B,hc,hC,_,hs⟩ := h K hi hd
  apply old_field_converse
  intro σ
  refine ⟨c,C,hc,hC,?_⟩
  simpa only [card_singleton,Nat.cast_one] using
    (hs {σ} (Or.inr (card_singleton σ))).1

/-- The v163 class count has exactly the strength of the registered
specialization. No converse from Old or OldIntervals is asserted. -/
theorem spectral96_iff_old_count : Spectral96 ↔ OldClassCount :=
  spectral96_iff_exceptional.trans old_count_iff_exceptional.symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_field_converse
#print axioms Erdos366.Skeleton.Neutral.windows96_iff_exceptional
#print axioms Erdos366.Skeleton.Neutral.spectral96_iff_exceptional
#print axioms Erdos366.Skeleton.Neutral.spectral96_iff_old_count
