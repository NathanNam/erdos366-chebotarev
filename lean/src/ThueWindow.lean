import KernelWindow
import ThueScan

namespace Thue366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

open Global366 Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange Weighted93 Mixed366

def filters (a : ℕ) : Prop :=
  Kernel366.filters a ∧
  (∀ u : ℕ, a=u^3 →
    (2^34 < u ∧ 2^102 < a) ∧
    (∀ {p c t : ℕ}, (c=1 ∨ c=3) → Nat.Prime p → u^2+u+1=c*p^3*t^2 →
      Limits c p t) ∧
    ∃ c d t : ℕ, (c=1 ∨ c=3) ∧ Squarefree d ∧
      (∀ p ∈ d.primeFactors, p%3=1 ∧ Odd ((a-1).factorization p)) ∧
      u^2+u+1=c*d^3*t^2 ∧ Limits c d t ∧ (2^150 ≤ u → 65539 ≤ d))

theorem necessary {n : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    filters (n+1) := by
  unfold filters
  simp only [Nat.add_sub_cancel]
  refine ⟨Kernel366.necessary hn hf hg,fun u he => ⟨cube_floor hn hf he,?_,full_factors hn hf he⟩⟩
  exact fun hc hp eq => full_mixed hn hf he hc hp eq

theorem sufficient (scan : NoncubeScan)
    (hc : ∀ a, Near a → filters a → 7*2^192 < 6*weight a →
      weight a^10 * (rest a * tax a (a-1)) < 5*2^9111 →
      traceValue a (a-1) ≤ 0.023846) :
    ¬ ∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) := by
  rintro ⟨n,hn,hf,hg⟩
  obtain ⟨hw,_,hb,hv⟩ := Mixed366.window (recover scan) hn hf hg
  have ha := large_of_weight (show 0 < n+1 by omega) hg (by omega)
  have near := near_of_full ha.le hg (by simpa using hf)
  exact hv.not_ge (by simpa using hc _ near (necessary hn hf hg) hw (by simpa using hb))

end Thue366
#print axioms Thue366.necessary
#print axioms Thue366.sufficient
