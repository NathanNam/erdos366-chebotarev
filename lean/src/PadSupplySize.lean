import SinkOutputs
import LeafAssign

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {K : Type} [Field K] [NumberField K] {M : ℕ}
namespace Station

def dyad (cap : ℕ) := Nat.log 2 (max 1 cap)+1
def tailDepth (r : ℕ) := prefixDepth (4*764*copies r)

theorem dyad_bounds (cap : ℕ) :
    0 < dyad cap ∧ cap ≤ copies (dyad cap) ∧
      copies (dyad cap) + 1 ≤ 2*max 1 cap := by
  have a := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (max 1 cap)
  have b := Nat.pow_log_le_self 2 (show max 1 cap ≠ 0 by omega)
  have c := count_eq (dyad cap)
  unfold dyad at *
  refine ⟨Nat.succ_pos _,by omega,?_⟩
  rw [c,pow_succ]
  omega

theorem dyad_least {r cap : ℕ} (hr : 0 < r) (hc : cap ≤ copies r) :
    dyad cap ≤ r := by
  have a := count_eq r
  have b := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ r from hr)
  have h : max 1 cap < 2^r := by omega
  exact Nat.succ_le_of_lt ((Nat.log_lt_of_lt_pow (by omega : max 1 cap ≠ 0)) h)

theorem spare (r : ℕ) : 4*764*copies r ≤ 2^tailDepth r :=
  (prefix_size _).2.1

theorem tree_small {r : ℕ} (hr : 0 < r) :
    Fintype.card (Leaves r (tailDepth r)) ≤ 6113*copies r := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,tailDepth]
  have h := (prefix_size (4*764*copies r)).2.2
  have a := count_eq r
  have b := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ r from hr)
  omega

theorem tree_linear {cap C n : ℕ} (hn : 0 < n) (hC : 0 < C) (hc : cap ≤ C*n) :
    copies (dyad cap) ≤ (2*C)*n ∧
    Fintype.card (Leaves (dyad cap) (tailDepth (dyad cap))) ≤ (12226*C)*n := by
  obtain ⟨hr,_,hm⟩ := dyad_bounds cap
  have h := tree_small hr
  have ho : max 1 cap ≤ C*n := max_le (Nat.mul_pos hC hn) hc
  simp only [mul_assoc]
  omega

end Station
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.dyad_bounds
#print axioms Station.dyad_least
#print axioms Station.spare
#print axioms Station.tree_small
#print axioms Station.tree_linear
