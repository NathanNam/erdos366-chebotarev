import A212Local

namespace Erdos366.Prices.Approx
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Filter NumberField Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K : Type*} [Field K] [NumberField K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The single corrected vector in the proof of Prices 2.11. -/
def corrected (B : Finset (Place K)) (c : Place K → K) (X : V) (Y : Place K → V) : V :=
  X - ∑ v ∈ B, c v • Y v

omit [NumberField K] in
theorem error_eq (B : Finset (Place K)) (c : Place K → K) (X : V)
    (Y : Place K → V) (w : Place K) :
    corrected B c X Y - (X - if w ∈ B then Y w else 0) =
      ∑ v ∈ B, ((if v = w then 1 else 0) - c v) • Y v := by
  simp only [corrected, sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', sub_sub_sub_cancel_left]

theorem error_bound {B : Finset (Place K)} {c : Place K → K} (X : V)
    (Y : Place K → V) {w : Place K} {g : V → ℝ} (hg : IsSeminorm w g)
    {F ε : ℝ} (hε : 0 ≤ ε) (hF : 0 ≤ F) (hY : ∀ v ∈ B, g (Y v) ≤ F)
    (hc : ∀ v ∈ B, w.abv ((if v = w then 1 else 0) - c v) ≤ ε) :
    g (corrected B c X Y - (X - if w ∈ B then Y w else 0)) ≤
      exp (arch w (log B.card)) * (ε * F) := by
  rw [error_eq]
  apply hg.sum_bound (mul_nonneg hε hF)
  intro v hv
  rw [hg.smul]
  exact mul_le_mul (hc v hv) (hY v hv) (hg.nonneg _) hε

theorem finite_bound {B : Finset (Place K)} {c : Place K → K} (X : V)
    (Y : Place K → V) (w : FinPlace K) {g : V → ℝ} (hg : IsSeminorm (Place.fin w) g)
    (hX : g X ≤ 1) (hY : ∀ v ∈ B, g (Y v) ≤ 1)
    {U : ℝ} (hU : 1 ≤ U) (hc : ∀ v ∈ B, w.abv (c v) ≤ U) :
    g (corrected B c X Y) ≤ U := by
  have hn : ¬ IsArch (Place.fin w) := by simp
  rw [corrected, sub_eq_add_neg]
  apply (hg.nonarch hn _ _).trans
  rw [hg.map_neg]
  refine max_le (hX.trans hU) (hg.sum_bound_nonarch hn (zero_le_one.trans hU) ?_)
  intro v hv
  rw [hg.smul]
  exact (mul_le_of_le_one_right (w.abv.nonneg _) (hY v hv)).trans (hc v hv)

end
end Erdos366.Prices.Approx
