import LevelClock
import LevelRead

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

abbrev Move (K : Type) [Field K] [NumberField K] (n j : ℕ) :=
  Aut K × Fin (n+1) × Fin j × Bool
abbrev Supply (T : Slots K M) (n j : ℕ) := (Axis T × Fin (n+1)) ⊕ Move K n j

variable (T : Slots K M) (C : Clock K n) (hc : 2*n ≤ Z)

def offer (v : Move K n j) (b : Bool) : Ask K Z :=
  (C.phase v.1 v.2.2.1.val v.2.2.2).ask v.2.1 hc v.1 b

def batch (j : ℕ) : Batch T (Supply T n j) (Move K n j) Z where
  source := Sum.elim (fun c => place T (rep c.1)) (fun v => place T v.1)
  ask := Sum.elim (fun _ => initial K hc) (fun v => offer C hc v true)
  sourceT := by rintro (a|a) <;> exact place_T T _
  sink v := place T v.1
  take v := absorb (offer C hc v false)
  sinkT _ := place_T T _
  empty _ _ := rfl

theorem legal [IsGalois ℚ K] (j : ℕ) : Exterior.Legal (batch T C hc j) := by
  constructor
  · rintro (a|v)
    · apply matched; exact fun _ _ => rfl
    · exact matched _ (Change.single _ _ hc _ true)
  · intro v
    exact compatible _ (Change.single _ _ hc _ false)

theorem small [IsGalois ℚ K] (n : ℕ) (hj : 1 ≤ j) :
    Fintype.card (Supply T n j) + Fintype.card (Move K n j) ≤
      5 * Module.finrank ℚ K * j * (n+1) := by
  have he : Fintype.card (Aut K) = Module.finrank ℚ K := by
    rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank]
  have h0 := Nat.mul_le_mul_right (n+1) ((axis_count T).trans (Nat.le_mul_of_pos_right _ hj))
  simp only [Supply,Move,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  rw [← he]
  calc
    _ ≤ (Fintype.card (Aut K)*j*(n+1)) + Fintype.card (Aut K)*((n+1)*(j*2)) +
        Fintype.card (Aut K)*((n+1)*(j*2)) := Nat.add_le_add_right (Nat.add_le_add_right h0 _) _
    _ = _ := by ring

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms legal
#print axioms small
