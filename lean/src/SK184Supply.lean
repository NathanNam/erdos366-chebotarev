import SK184Periods
import OAI.NumberTheory.Beal.PrimeEstimate.Main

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
/-- Only ordinary rational primes are used. -/
theorem ordinary184 : supply184 (fun _ => True) := by
  intro ε hε
  obtain ⟨c,hc,h⟩ := PrimeEstimate.result.exists_prime
  have he : ∀ᶠ x : ℝ in atTop, exp (-c * √x) ≤ ε := by
    simp only [neg_mul]
    exact (tendsto_exp_neg_atTop_nhds_zero.comp <| tendsto_sqrt_atTop.const_mul_atTop hc)
      |>.eventually_le_const hε
  filter_upwards [h,he] with x hx h'
  obtain ⟨p,hp,hu⟩ := hx
  exact ⟨p,trivial,hp.le,hu.le.trans (by gcongr)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ordinary184
