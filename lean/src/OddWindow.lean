import OddLimit
import OddClassify

namespace Odd366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

open Global366 Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange Weighted93 Mixed366

def filters (a : ℕ) : Prop :=
  Full366.filters a ∧
  (∀ u : ℕ, a=u^3 → spread (a-1) u ∧ 3 ≤ (a-1).primeFactors.card) ∧
  (Sieve366.High a → twoPrimes (a-1) ∧ 4 ≤ (a-1).primeFactors.card)

theorem necessary {n : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    filters (n+1) := by
  unfold filters
  simp only [Nat.add_sub_cancel]
  exact ⟨Full366.necessary hn hf hg,
    fun _ he => ⟨all_cubes hn hf he,three hn hf he⟩,high hn hf hg⟩

theorem sufficient (scan : ShortScan)
    (hc : ∀ a, Near a → filters a → 7*2^192 < 6*weight a →
      weight a^10 * (rest a * tax a (a-1)) < 5*2^9111 →
      traceValue a (a-1) ≤ 0.023846) :
    ¬ ∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) := by
  rintro ⟨n,hn,hf,hg⟩
  obtain ⟨hw,_,hb,hv⟩ := Mixed366.window scan hn hf hg
  have ha := large_of_weight (show 0 < n+1 by omega) hg (by omega)
  have near := near_of_full ha.le hg (by simpa using hf)
  exact hv.not_ge (by simpa using hc _ near (necessary hn hf hg) hw (by simpa using hb))

end Odd366
#print axioms Odd366.necessary
#print axioms Odd366.sufficient
