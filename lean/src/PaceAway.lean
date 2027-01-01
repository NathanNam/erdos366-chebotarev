import PaceSchedule
import ExteriorVolume

/-! The actual auxiliary orders give both outside priorities at every
event, including events with empty auxiliary spaces. -/
namespace Global366.SlotEnergy.Component.Interlace
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {S C : Type} {n : ℕ} {p : S → Spec} {cl : S → C} {v w : State S n}
open Module Exterior
namespace Event
variable {e : Event C} {z : S}
theorem raising (r : e.Ready p cl v) (hz : cl z ≠ e.who) (hu : e.up = true) :
    ∀ i j, e.auxIn p cl n z j ≤ v z i := by
  intro i j
  simpa only [auxIn,offer,hz,ite_false,hu,ite_true] using r.guard z hz i

theorem lowering (r : e.Ready p cl v) (hz : cl z ≠ e.who) (hu : e.up = false) :
    ∀ i j, v z i ≤ e.auxIn p cl n z j := by
  intro i j
  simpa only [auxIn,offer,hz,ite_false,hu,Bool.false_eq_true] using r.guard z hz i

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

theorem other_piece (r : e.Ready p cl v) (hz : cl z ≠ e.who)
    (a : Basis (Fin (n+1)) K V) (b : Basis (e.Aux p cl n) K W)
    (ι : W →ₗ[K] V) (π : V →ₗ[K] W) (k : ℕ) :
    if e.up then Increase a b (v z) (e.auxIn p cl n z) ι k
    else Decrease a b (v z) (e.auxIn p cl n z) π k := by
  cases hu : e.up
  · exact lower_step a b _ _ (lowering r hz hu) π k
  · exact raise_step a b _ _ (raising r hz hu) ι k

theorem no_exchange (r : e.Ready p cl v) (hz : cl z ≠ e.who) :
    e.advance p cl v z = v z ∧ e.auxOut p cl v z = e.auxIn p cl n z := by
  refine ⟨advance_away r hz,?_⟩
  funext j
  rw [residual r]
  simp only [auxIn,offer,hz,ite_false]
end Event

end
end Global366.SlotEnergy.Component.Interlace
open Global366.SlotEnergy.Component.Interlace
#print axioms Event.raising
#print axioms Event.lowering
#print axioms Event.other_piece
