import FullBound

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal Factor366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w z Y ω : PadicAlgCl p.val} {d t q g : ℝ} {n : ℕ}

open Global366 Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange Weighted93 Mixed366
set_option exponentiation.threshold 50000

def filters (a : ℕ) : Prop :=
  Sieve366.filters a ∧ a^100 < 2^45561 ∧ weight a^50 < 2^45561

theorem necessary (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    filters (n+1) :=
  ⟨Sieve366.necessary hn hf hg,size hn hf hg,weight_size hn hf hg⟩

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

end
end Full366
#print axioms Full366.necessary
#print axioms Full366.sufficient
