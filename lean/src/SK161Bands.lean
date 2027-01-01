import SK161BandsGeometry
import SK161Range
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

/-- One old/current pair can meet primes at enormous heights, but their
total reciprocal logarithmic weight only costs the two logarithmic widths. -/
theorem old_meets_log {κ : ℝ} (hκ : 0 < κ) (I J : Band) :
    (∑ p ∈ meets κ I J, Real.log p.val / (p.val:ℝ)) ≤
      100 * (1 + (Calibration.logSize J + Calibration.logSize I)) := by
  rw [← old_meets_width hκ I J]
  refine prime_log_range _ _ _ (div_pos J.pos (mul_pos hκ I.hi_pos))
    ?_ (fun _ h => old_meets_bounds hκ h)
  exact div_le_div₀ J.hi_pos.le J.lt.le (mul_pos hκ I.pos)
    (mul_le_mul_of_nonneg_left I.lt.le hκ.le)

/-- Summing once per prime, not per occurrence in a packet, the full
growing set has O(G²) weight. This needs only the geometry, and in
particular no uniform upper bound on the largest prime. -/
theorem old_large_log_bound (q : ∀ G : ℕ, Plan d G) (hg : geometry d q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ G : ℕ in atTop,
      (∑ p ∈ large d (q G), Real.log p.val / (p.val:ℝ)) ≤ C * (G:ℝ)^2 := by
  obtain ⟨C,B,hC,he⟩ := old_log_cover d q hg
  refine ⟨C * ((B.card:ℝ)+1) * 300, by positivity, ?_⟩
  filter_upwards [he,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop 1)] with G hG h1
  obtain ⟨hb,A,ha,hA,hs⟩ := hG
  refine (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => div_nonneg
    (Real.log_nonneg (by exact_mod_cast p.property.one_le)) (Nat.cast_nonneg _))).trans ?_
  calc
    _ ≤ (A.card:ℝ) * ((B.card:ℝ) * (300 * G)) := by
      refine old_biUnion_bound A _ _ fun J hJ => old_biUnion_bound B _ _ fun I hI => ?_
      exact (old_meets_log (q G).pos I J).trans (by linarith only [h1,hb I hI,hA J hJ])
    _ ≤ C * G * (((B.card:ℝ)+1) * (300 * G)) :=
      mul_le_mul ha (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old_meets_log
#print axioms Erdos366.Skeleton.Neutral.old_large_log_bound
