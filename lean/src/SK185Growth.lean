import SK185Safe

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

open Real
/-- The exponent J is fixed before G and before all input matrices.
The bound is uniform over every prime permitted in forPresentation. -/
theorem growth185 (K : Type) [Field K] [NumberField K] (J m : ℕ)
    (C : ℝ) (hC : 0 < C) :
    ∀ᶠ G : ℕ in atTop, ∃ X : ℝ, 2 ≤ X ∧ (m:ℝ) ≤ X ∧ exp ((G:ℝ)^2) ≤ X ∧
      exp (C*(G:ℝ)^3) ≤ X ∧ C ≤ X ∧
      ∀ p : ℕ, p.Prime → (G:ℝ)^6/2 ≤ log p →
        ∀ z : K, box185 (X^J) z → safe p z := by
  let D := (Module.finrank ℚ K : ℝ) * J * (C+1)
  have ht : Tendsto (fun G : ℕ => (G:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (2:ℝ)),
    ht.eventually (eventually_ge_atTop (m:ℝ)),ht.eventually (eventually_ge_atTop C),
    ht.eventually (eventually_gt_atTop (2*D))] with G hg hm hc hd
  have h₁ : 1 ≤ (G:ℝ) := by linarith
  have h₂ : (G:ℝ) ≤ (G:ℝ)^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ h₁ (show 1 ≤ (3:ℕ) by decide))
  have h₃ : (G:ℝ)^3 ≤ (C+1)*(G:ℝ)^3 :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  let X := exp ((C+1)*(G:ℝ)^3)
  have he : (G:ℝ) ≤ X := (h₂.trans h₃).trans
    (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _))
  refine ⟨X,hg.trans he,hm.trans he,
    exp_le_exp.mpr ((pow_le_pow_right₀ h₁ (show 2 ≤ (3:ℕ) by decide)).trans h₃),
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    hc.trans he,fun p hp hb z hz => ?_⟩
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  refine safe185 (pow_pos (exp_pos _) _) hp ?_ hz
  rw [← exp_nat_mul,← exp_nat_mul,← lt_log_iff_exp_lt hp']
  have hpos : 0 < (G:ℝ)^3 := pow_pos (by linarith) _
  calc
    _ = D * (G:ℝ)^3 := by unfold D; ring
    _ < (G:ℝ)^6 / 2 := by
      have h := mul_lt_mul_of_pos_right (hd.trans_le h₂) hpos
      linarith only [h]
    _ ≤ _ := hb

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.growth185
