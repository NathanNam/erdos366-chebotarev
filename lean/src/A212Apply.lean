import A212Combine

namespace Erdos366.Prices.Approx
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Filter NumberField Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K : Type*} [Field K] [NumberField K]

/-- Prices 1573–1632, simultaneous local norm estimates for the corrected
vector. All coefficients are chosen before the space or any of the vectors.
This covers the algebra and local norms, leaving the tensor prices separate. -/
theorem corrections {B T : Finset (Place K)} (hd : Disjoint B T)
    {R δ L : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hL : 0 < L) :
    ∃ P : Finset Nat.Primes,
      (∀ w : FinPlace K, Place.fin w ∈ B ∪ T → w.resPrime ∉ P) ∧
      ∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (z : Place K → 𝓞 K) (c : Place K → K),
        0 < m ∧ (∀ p : Nat.Primes, p.val ∣ m → p ∈ P) ∧
        (∀ v ∈ B, c v = (z v : K) / (m : K)) ∧
        (∀ v ∈ B, c v ≠ 0 ∧
        (∀ w ∈ B, w.abv ((if v = w then 1 else 0) - c v) ≤ exp (-R * n)) ∧
        (∀ w ∈ T, w.abv (c v) ≤ exp (-R * n)) ∧
        (∀ w : FinPlace K, w.resPrime ∈ P → w.abv (c v) ≤ exp (n * (δ / (2 * L)))) ∧
        (∀ w : FinPlace K, w.resPrime ∉ P → w.abv (c v) ≤ 1)) ∧
        ∀ {V : Type*} [AddCommGroup V] [Module K V] (X : V) (Y : Place K → V),
          (∀ w ∈ B ∪ T, ∀ g : V → ℝ, IsSeminorm w g →
            ∀ F : ℝ, (∀ v ∈ B, g (Y v) ≤ exp F) →
            g (corrected B c X Y - (X - if w ∈ B then Y w else 0)) ≤
              exp (arch w (log B.card) + (-R * n + F))) ∧
          (∀ (w : FinPlace K) (g : V → ℝ), IsSeminorm (Place.fin w) g →
            g X ≤ 1 → (∀ v ∈ B, g (Y v) ≤ 1) →
            g (corrected B c X Y) ≤
              if w.resPrime ∈ P then exp (n * (δ / (2 * L))) else 1) := by
  obtain ⟨P,hP,h⟩ := multipliers hd hR hδ hL
  refine ⟨P,hP,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨m,z,c,hm,hs,hz,hc⟩ := hn
  refine ⟨m,z,c,hm,hs,hz,hc,?_⟩
  intro V _ _ X Y
  constructor
  · intro w hw g hg F hY
    rw [exp_add, exp_add]
    apply error_bound X Y hg (exp_pos _).le (exp_pos _).le hY
    intro v hv
    rcases Finset.mem_union.mp hw with hw | hw
    · exact (hc v hv).2.1 w hw
    · have hne : v ≠ w := fun e => Finset.disjoint_left.mp hd hv (e.symm ▸ hw)
      rw [ite_eq_right hne, zero_sub, w.abv.map_neg]
      exact (hc v hv).2.2.1 w hw
  · intro w g hg hX hY
    apply finite_bound X Y w hg hX hY
    · split
      · exact one_le_exp_iff.mpr (by positivity)
      · exact le_rfl
    intro v hv
    split
    next hp => exact (hc v hv).2.2.2.1 w hp
    next hp => exact (hc v hv).2.2.2.2 w hp

end
end Erdos366.Prices.Approx
