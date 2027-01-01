import A212Uniform

namespace Erdos366.Prices.Approx
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Gauge
open Filter NumberField Real
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K : Type*} [Field K] [NumberField K]

/-- Prices Lemma 2.12 (lem:A-approx) and the two estimates at lines 1424–1443.
No disjointness or inclusion of all infinite places is needed. We may
also insist that every numerator used in the approximation is nonzero. -/
theorem lemma_2_12 (B T : Finset (Place K)) {R δ L : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hL : 0 < L) :
    ∃ P : Finset Nat.Primes,
      (∀ w : FinPlace K, Place.fin w ∈ B ∪ T → w.resPrime ∉ P) ∧
      ∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (z : Place K → 𝓞 K) (c : Place K → K),
        0 < m ∧ (∀ p : Nat.Primes, p.val ∣ m → p ∈ P) ∧
        (∀ v ∈ B, (z v : K) ≠ 0 ∧ c v = (z v : K) / (m : K)) ∧
        (∀ v ∈ B, ∀ w ∈ B ∪ T,
          w.abv (c v - if v = w then 1 else 0) ≤ exp (-R * n)) ∧
        (∀ p ∈ P, L / (n : ℝ) * log (padicNorm p.val (1 / (m : ℚ)) : ℝ) ≤ δ / 2) := by
  obtain ⟨P,hP,h⟩ := uniform (B ∪ T) hR hδ hL
  refine ⟨P,hP,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨m,hm,hs,hp,hu⟩ := hn
  let a (v w : Place K) : K := if v = w then 1 else 0
  have ha (v : Place K) (w : FinPlace K) (_ : Place.fin w ∈ B ∪ T) :
      w.abv (a v (.fin w)) ≤ 1 := by
    unfold a
    split <;> simp
  choose z hz he using fun v => hu (a v) (ha v) 0
  exact ⟨m,z,fun v => (z v : K) / (m : K),hm,hs,fun v _ => ⟨hz v,rfl⟩,
    fun v _ => he v,hp⟩

end
end Erdos366.Prices.Approx
