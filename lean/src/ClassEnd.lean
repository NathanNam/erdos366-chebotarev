import ClassBounds
import CubeEnd

namespace Class366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Mixed366 Real

open Global366 Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange Weighted93

def filters (a : ℕ) : Prop :=
  CubeTail366.filters a ∧
  (Good3 (a-1) → mass a * 2^(atTwo a)<2^8640 ∧ weight a < 2^864) ∧
  (Good3 (a-1) → Small (a-1) → mass a * 2^(atTwo a)<2^7444 ∧
    weight a < 2^745 ∧ a<2^373) ∧
  (∀ h : ℕ, a-1=3*h^2 → a < 2^365 ∧ weight a < 2^743 ∧
     ∀ x y z : ℕ, 0<x → 0<y → 0<z → a=x^3*y^4*z^5 → 19≤y*z)

theorem necessary {n : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    filters (n+1) := by
  unfold filters
  simp only [Nat.add_sub_cancel]
  refine ⟨CubeTail366.necessary hn hf hg,?_,?_,?_⟩
  · exact fun h3 => ⟨upper hn hf hg h3 false (by simp),good_cut hn hf hg h3⟩
  · exact fun h3 hs => ⟨upper hn hf hg h3 true (fun _ => hs),small_cut hn hf hg h3 hs⟩
  · intro h he
    obtain ⟨a,b⟩ := square_bounds hn he hf hg
    exact ⟨a,b,fun _ _ _ => coeff_min hn he hf hg⟩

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
end Class366
#print axioms Class366.necessary
#print axioms Class366.sufficient
