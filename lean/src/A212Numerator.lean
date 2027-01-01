import A212Radius

namespace Erdos366.Prices.Approx
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Filter NumberField Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K : Type*} [Field K] [NumberField K]

theorem finite_nat (w : FinPlace K) (m : ℕ) : w.abv (m : K) ≤ 1 := by
  simpa [RingOfIntegers.coe_eq_algebraMap] using w.abv_le_one (m : 𝓞 K)

/-- One scalar covers the finite congruences and the infinite targets at once.
The targets may be arbitrary field elements, integral at the respective
finite places. One prescribed field element can be excluded. -/
theorem numerator {m C n : ℕ} {R : ℝ} (hm : 0 < m) (hC : 0 < C)
    (hL : fieldLoss K - 50 ≤ log m - n * (R + log C))
    (a : Place K → K) (ha : ∀ w : FinPlace K, w.abv (a (.fin w)) ≤ 1)
    (y : K) :
    ∃ z : 𝓞 K, (z : K) ≠ y ∧
      (∀ w : FinPlace K, w.abv ((z : K) - m * a (.fin w)) ≤ w.abv (C : K) ^ n) ∧
      (∀ w : InfinitePlace K, w ((z : K) - m * a (.inf w)) ≤ m * exp (-R * n)) := by
  let L := log m - n * (R + log C)
  have hmean := radius_mean (K := K) C n L
  have hexact : ∀ w : Place K, ¬ w.IsInf →
      ∃ b : K, w.abv b = exp (radius C n L w) := by
    rintro (w|w) hw
    · exact False.elim (hw (Place.isInf_inf _))
    · exact ⟨(C : K)^n, (radius_fin hC n L w).symm⟩
  let c (w : Place K) := m * a w
  have hc (w : FinPlace K) : w.abv (c (.fin w)) ≤ 1 := by
    rw [show c (.fin w) = (m : K) * a (.fin w) from rfl, map_mul]
    exact (mul_le_of_le_one_right (w.abv.nonneg _) (ha w)).trans (finite_nat w m)
  have he : ∀ᶠ w : Place K in cofinite, w.abv (c w) ≤ 1 :=
    Place.eventually_iff_fin.mpr (Eventually.of_forall hc)
  obtain ⟨z,hz,h⟩ := cover_ne hmean.light hexact (hL.trans_eq hmean.eq.symm) c he y
  have hf (w : FinPlace K) : w.abv (z - c (.fin w)) ≤ w.abv (C : K) ^ n := by
    simpa only [radius_fin hC, Place.abv_fin, map_pow] using h (.fin w)
  have hi : IsIntegral ℤ z := by
    apply (FinPlace.isIntegral_iff z).mpr
    intro w
    have hb := (w.isNonarchimedean (z - c (.fin w)) (c (.fin w))).trans
      (max_le ((hf w).trans (pow_le_one₀ (w.abv.nonneg _) (finite_nat w C))) (hc w))
    rwa [sub_add_cancel] at hb
  refine ⟨⟨z,hi⟩,hz,hf,fun w => ?_⟩
  exact (h (.inf w)).trans_eq (radius_inf hm R n w)

end
end Erdos366.Prices.Approx
