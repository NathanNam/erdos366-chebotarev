import A212Divide
import A212Den

namespace Erdos366.Prices.Approx
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Filter NumberField Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K : Type*} [Field K] [NumberField K]

/-- One fixed set of primes and one denominator at each large n work
simultaneously for all targets integral at the requested finite places.
The numerator can avoid any one specified element of the field. -/
theorem uniform (A : Finset (Place K)) {R δ L : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hL : 0 < L) :
    ∃ P : Finset Nat.Primes,
      (∀ w : FinPlace K, Place.fin w ∈ A → w.resPrime ∉ P) ∧
      ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, 0 < m ∧ (∀ p : Nat.Primes, p.val ∣ m → p ∈ P) ∧
        (∀ p ∈ P, L / (n : ℝ) * log (padicNorm p.val (1 / (m : ℚ)) : ℝ) ≤ δ / 2) ∧
        ∀ a : Place K → K, (∀ w : FinPlace K, Place.fin w ∈ A → w.abv (a (.fin w)) ≤ 1) →
        ∀ y : K, ∃ z : 𝓞 K, (z : K) ≠ y ∧
          ∀ w ∈ A, w.abv ((z : K) / (m : K) - a w) ≤ exp (-R * n) := by
  obtain ⟨S,C,hC,hs⟩ := finite_data A hR
  obtain ⟨P,hP,h⟩ := denominators S hδ hL (R + log C) (fieldLoss K - 50)
  have havoid (w : FinPlace K) (hw : Place.fin w ∈ A) : w.resPrime ∉ P :=
    fun hp => Finset.disjoint_left.mp hP hp (hs w hw).1
  refine ⟨P,havoid,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨m,hm,hsupp,hbound,haux⟩ := hn
  refine ⟨m,hm,hsupp,haux,fun a ha y => ?_⟩
  let b : Place K → K := fun w => if w ∈ A then a w else 0
  have hb (w : FinPlace K) : w.abv (b (.fin w)) ≤ 1 := by
    by_cases hw : Place.fin w ∈ A
    · simpa [b,hw] using ha w hw
    · simp [b,hw]
  obtain ⟨z,hz,he⟩ := approximate A hm hC hbound (fun w hw =>
    ⟨fun hd => havoid w hw (hsupp _ hd), (hs w hw).2⟩) b hb y
  refine ⟨z,hz,fun w hw => ?_⟩
  simpa only [b, ite_eq_left hw] using he w hw

end
end Erdos366.Prices.Approx
