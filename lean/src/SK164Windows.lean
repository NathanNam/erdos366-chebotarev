import SK164Abel
import SK164Edge
import SK164Fibres
import SK164Uniform
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Prime Finset MeasureTheory Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

/-- Exact second clause of the register, prior to unifying rates. -/
def oldWindowError (S : Finset (Gal(E/ℚ))) (b B : ℝ) : Prop :=
  ∀ J : Set ℝ, J.Nonempty → Set.OrdConnected J → BddBelow J → BddAbove J →
    2 ≤ sInf J →
    |intervalSum S J - ((S.card : ℝ) / Module.finrank ℚ E) * (∫ t in J, (1 : ℝ) / t)| ≤
      B * Real.exp (-b * Real.sqrt (Real.log (sInf J)))

omit [IsGalois ℚ E] in
theorem oldWindowError_mono (S : Finset (Gal(E/ℚ))) (c C b B : ℝ)
    (_hb : 0 < b) (hC : 0 < C) (hc : b ≤ c) (hB : C ≤ B)
    (h : oldWindowError S c C) : oldWindowError S b B := by
  intro J hn hj hl hu hx
  refine (h J hn hj hl hu hx).trans ?_
  simpa only [one_mul] using old_rate_mono (t := sInf J) hC hc hB zero_le_one

theorem old_all_windows {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ (S : Finset (Gal(E/ℚ))) (t : ℝ), 2 ≤ t →
      |logSum S t - ((S.card:ℝ) / Module.finrank ℚ E) * t| ≤
        C * (t * Real.exp (-c * Real.sqrt (Real.log t)))) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ S : Finset (Gal(E/ℚ)), oldWindowError S b B := by
  apply old_uniform oldWindowError oldWindowError_mono
  intro S
  let d := (S.card:ℝ) / Module.finrank ℚ E
  obtain ⟨k,K,hk,hK,hw⟩ := old_abel_exp (oldWeight S) d c C hc hC
    (by intro t ht; rw [oldWeight_sum]; exact h S t ht)
  obtain ⟨b,B,hb,hB,hj⟩ := old_edges_exp (oldWeight S) d k K hk hK (oldWeight_le S) hw
  refine ⟨b,B,hb,hB,?_⟩
  intro J hn hi hl hu hx
  rw [← oldWeight_interval]
  exact hj J hn hi hl hu hx

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldWindowError
#print axioms Erdos366.Skeleton.Neutral.oldWindowError_mono
#print axioms Erdos366.Skeleton.Neutral.old_all_windows
