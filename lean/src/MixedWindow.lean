import MixedCut
import FieldEnd

namespace Mixed366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

open Global366 Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange Weighted93

theorem window (scan : ShortScan) {n : ℕ} (hn : 0<n)
    (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    7*2^192 < 6*weight (n+1) ∧ weight (n+1) < 2^912 ∧
    weight (n+1)^10 * (rest (n+1)*tax (n+1) n) < 5*2^9111 ∧
    0.023846 < traceValue (n+1) n := by
  have hw : 7*2^192 < 6*weight (n+1) := by
    obtain ⟨x,y,z,hx,hy,hz,hs,he,h⟩ := cube_full_factors (show 0 < n+1 by omega) hg
    by_contra! hb
    rw [h] at hb
    have hh := scan x y z hx hy hz hs (by omega) hb
    rw [←he,Nat.add_sub_cancel] at hh
    exact hh hf
  have ha := large_of_weight (show 0 < n+1 by omega) hg (by omega)
  have hb : Nat.Full 2 (n+1-1) := by simpa using hf
  have near := near_of_full ha.le hg hb
  refine ⟨hw,weight_bound hf hg,budget_bound hf hg,?_⟩
  by_contra! hv
  have ht := near.power (by simpa using hv)
  exact hw.not_ge (powerful_cut ha.le hb ht)

theorem bounded_reduction (scan : ShortScan)
    (hc : ∀ a, Near a → 7*2^192 < 6*weight a → weight a < 2^912 →
      weight a^10 * (rest a * tax a (a-1)) < 5*2^9111 →
      traceValue a (a-1) ≤ 0.023846) :
    ¬ ∃ n : ℕ, 0<n ∧ Nat.Full 2 n ∧ Nat.Full 3 (n+1) := by
  rintro ⟨n,hn,hf,hg⟩
  obtain ⟨hw,hu,hb,hv⟩ := window scan hn hf hg
  have ha := large_of_weight (show 0 < n+1 by omega) hg (by omega)
  have near := near_of_full ha.le hg (by simpa using hf)
  exact hv.not_ge (by simpa using hc _ near hw hu (by simpa using hb))

end
end Mixed366
#print axioms Mixed366.window
#print axioms Mixed366.bounded_reduction
