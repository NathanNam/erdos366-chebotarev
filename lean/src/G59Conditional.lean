import R59Realize

namespace Erdos366.ConeBridge
open OAI.NumberTheory.Transcendence.Arith
open Erdos366.Prices.Laws Erdos366.Empirical
open MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

local notation "Qbar" => AlgebraicClosure ℚ
variable {K : Type} [Field K] [NumberField K] {t : ℝ}

/-- Select finitely many places and subtract the conditional local price
from the common height before weighting each difference. -/
def SelectedBound (i : K →+* Qbar) (ρ : PairLaws Qbar) (ht : 0 < t)
    (H : ℝ) (P : Rear.Losses t) (c : ℝ) : Prop :=
  ∀ (U : Finset (FinPlace ℚ)) (V : ∀ u : FinPlace ℚ, Finset (PPlace K u.resPrime.val)),
    (∑ u ∈ U, ∑ z ∈ V u, z.val.place.weight *
      (H - (∫ q in event i t u {z}, P u q ∂(induced ρ ht u : Measure (LocalPair Qbar u t))) /
        z.val.place.weight)) ≤ c

/-- The place marginal gives the event mass. Integrability of the local
price follows from integrability of its difference from the height. -/
theorem selected_bound {i : K →+* Qbar} {ρ : PairLaws Qbar} {ht : 0 < t}
    {H : ℝ} {P : Rear.Losses t} {c : ℝ} (hm : Marginals ρ)
    (hc : Rear.Conclusion i ρ ht (fun u q => H - P u q) c) :
    SelectedBound i ρ ht H P c := by
  intro U V
  refine le_trans (le_of_eq ?_) (hc.2.2.2.2 U V)
  unfold wanted
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
  have hH : Integrable (fun _ => H) (induced ρ ht u : Measure (LocalPair Qbar u t)) :=
    integrable_const H
  have hp : Integrable (P u) (induced ρ ht u : Measure (LocalPair Qbar u t)) := by
    simpa only [Pi.sub_def,sub_sub_cancel] using hH.sub (hc.1 u)
  have hmass := (selected hm ht i u {z} (P u) hp).1
  rw [Finset.sum_singleton] at hmass
  rw [integral_sub hH.integrableOn hp.integrableOn,setIntegral_const,hmass,
    smul_eq_mul,sub_div,mul_div_cancel_left₀ _ z.val.place.weight_pos.ne']

end
end Erdos366.ConeBridge
