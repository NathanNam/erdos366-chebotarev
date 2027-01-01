import SupplyBatch

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K : Type} [Field K] [NumberField K] {M Z k t : ℕ} {X : ℝ}

variable {I J : Type} [Fintype I] [Fintype J] {a e j n : ℕ}

theorem incoming_count (I J : Type) [Fintype I] [Fintype J] (k : ℕ) :
    Fintype.card (Incoming I J k) = Fintype.card I * (4*k+3) + Fintype.card J * (2*k) := by
  simp only [Incoming,Issued,Station.Line,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_option,Fintype.card_fin]
  ring

theorem remaining_count (I J : Type) [Fintype I] [Fintype J] (k : ℕ) :
    Fintype.card (Remaining I J k) = (Fintype.card I * 2 + Fintype.card J) * (2*k+1) := by
  simp only [Remaining,Lowering,Station.Line,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_option,Fintype.card_fin]

theorem count_balance (I J : Type) [Fintype I] [Fintype J] (k : ℕ) :
    Fintype.card (Incoming I J k) + Fintype.card J =
      Fintype.card (Remaining I J k) + Fintype.card I := by
  rw [incoming_count,remaining_count]
  ring

theorem linear_count (hk : 0 < k) (hn : 0 < n)
    (h : Fintype.card I + Fintype.card J ≤ a*e*j*(n+1)) :
    Fintype.card (Incoming I J k) ≤ (14*k*a*e*j)*n := by
  rw [incoming_count]
  calc
    _ ≤ (Fintype.card I + Fintype.card J) * (7*k) := by
      rw [add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
    _ ≤ a*e*j*(2*n)*(7*k) :=
      Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by ring

theorem scalar_count (hk : 0 < k)
    (h : Fintype.card I + Fintype.card J ≤ a*e*j*(n+1)) :
    (Fintype.card (Remaining I J k):ℝ) ≤ (6*(a:ℝ)) * e * j * ((n:ℝ)+1) * k := by
  rw [remaining_count]
  have hh : (Fintype.card I * 2 + Fintype.card J) * (2*k+1) ≤ 6*a*e*j*(n+1)*k := by
    calc
      _ ≤ (a*e*j*(n+1)*2) * (3*k) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  exact_mod_cast hh

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms incoming_count
#print axioms remaining_count
#print axioms count_balance
#print axioms linear_count
#print axioms scalar_count
