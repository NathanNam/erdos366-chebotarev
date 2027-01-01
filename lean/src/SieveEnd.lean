import SievePure

namespace Sieve366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Mixed366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

open Global366 Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange Weighted93

def filters (a : ℕ) : Prop :=
  Factor366.filters a ∧
  (a.factorization 5=5 → mass a * tax a (a-1) * 5^35 < 5*2^9111 ∧
    weight a < 2^903 ∧ a < 2^445 ∧ 1000000 * a < 1127051 * 2^444) ∧
  (High a → (a-1).factorization 3 ≤ 2 ∧ ∃ u : ℕ, a=u^3 ∧ Squarefree u ∧
    Nat.Coprime u 6 ∧ Factor366.primitiveHit (a-1) u) ∧
  (2^910 ≤ weight a → 2^455 ≤ a ∧ a < 2^456 ∧ (a-1).factorization 3 ≤ 2 ∧
    ∀ p ∈ a.primeFactors, 3 < p ∧ a.factorization p=3) ∧
  (Factor366.noOdd (a-1) → a < 2^451 ∧ weight a < 2^910)

theorem necessary {n : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    filters (n+1) := by
  unfold filters
  simp only [Nat.add_sub_cancel]
  exact ⟨Factor366.necessary hn hf hg, fifth hf hg, high_cube hn hf hg,
    upper_band hn hf hg, even_class hn hf hg⟩

theorem sufficient (scan : ShortScan)
    (hc : ∀ a, Near a → filters a → 7*2^192 < 6*weight a → weight a < 2^912 →
      weight a^10 * (rest a * tax a (a-1)) < 5*2^9111 →
      traceValue a (a-1) ≤ 0.023846) :
    ¬ ∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) := by
  rintro ⟨n,hn,hf,hg⟩
  obtain ⟨hw,hu,hb,hv⟩ := Mixed366.window scan hn hf hg
  have ha := large_of_weight (show 0 < n+1 by omega) hg (by omega)
  have near := near_of_full ha.le hg (by simpa using hf)
  exact hv.not_ge (by simpa using hc _ near (necessary hn hf hg) hw hu (by simpa using hb))

end
end Sieve366
#print axioms Sieve366.necessary
#print axioms Sieve366.sufficient
