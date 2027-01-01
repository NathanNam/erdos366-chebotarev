import KernelProduct
import KernelPrime
import OddWindow

namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

open Global366 Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange Weighted93 Mixed366

def filters (a : ℕ) : Prop :=
  Odd366.filters a ∧
  (∀ u : ℕ, a=u^3 →
    (4099 ≤ oddProduct (a-1) ∧ (2^450 ≤ a → 65539 ≤ oddProduct (a-1))) ∧
    PrimeTests (a-1) u ∧
    ∃ c d t : ℕ, (c=1 ∨ c=3) ∧ 0<t ∧ Squarefree d ∧
      (∀ p ∈ d.primeFactors, p%3=1) ∧ u^2+u+1=c*d^3*t^2 ∧
      (∀ p ∈ d.primeFactors, Odd ((a-1).factorization p)) ∧
      (4099 ≤ d ∧ (2^150 ≤ u → 65539 ≤ d)) ∧
      (u%2=1 → (c=1 ∧ d%12=7) ∨ (c=3 ∧ d%12=1))) ∧
  (Sieve366.High a → 65539 ≤ oddProduct (a-1) ∧
    (3 ∣ (a-1) → 5 ≤ (a-1).primeFactors.card))

theorem necessary {n : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    filters (n+1) := by
  unfold filters
  simp only [Nat.add_sub_cancel]
  refine ⟨Odd366.necessary hn hf hg,?_,top hn hf hg⟩
  intro u he
  obtain ⟨c,d,t,hc,_,ht,hs,hp,eq,ho⟩ := decompose hn hf he
  exact ⟨product_bounds hn hf he, passes hn hf he, c,d,t,hc,ht,hs,hp,eq,ho,
    size_kernel hn hf he hc hs hp eq, fun h => twelve hn hf he h hc hs hp eq⟩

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

end Kernel366
#print axioms Kernel366.necessary
#print axioms Kernel366.sufficient
