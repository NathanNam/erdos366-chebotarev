import PaceFlow

/-! One physical V for every piece. A basis is chosen per class.
The event uses the chosen class's basis, including at every other piece. -/
namespace Global366.SlotEnergy.Component.Interlace
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {S C : Type} {n : ℕ} {p : S → Spec} {cl : S → C} {v w : State S n}
open Module Exterior
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (F : C → Basis (Fin (n+1)) K V)

namespace Event
variable {W : Type} [AddCommGroup W] [Module K W] {e : Event C}

theorem flow (r : e.Ready p cl v) (z : S) (b : Basis (e.Aux p cl n) K W) (k : ℕ) :
    let ι := inc (F e.who) b
    let π := proj (F e.who) b
    let A := cut (F (cl z)) (v z) k
    let B := cut b (e.auxIn p cl n z) k
    ongoing e.up ι π A B = cut (F (cl z)) (e.advance p cl v z) k ∧
    discharged e.up ι π A B = cut b (e.auxOut p cl v z) k := by
  dsimp only
  by_cases hz : cl z = e.who
  · rw [hz]
    exact own_flow r hz (F e.who) b k
  obtain ⟨hA,hB⟩ := no_exchange r hz
  rw [hA,hB]
  cases hu : e.up
  · exact fixed_down _ _ _ _ (lower_guard (F (cl z)) b _ _ (lowering r hz hu) k)
  · exact fixed_up _ _ _ _ (raise_guard (F (cl z)) b _ _ (raising r hz hu) k)

variable (K : Type) [Field K] (p : S → Spec) (cl : S → C) (n : ℕ) (e : Event C)
def standard : Basis (e.Aux p cl n) K (e.Aux p cl n → K) :=
  Pi.basisFun K (e.Aux p cl n)
end Event

def change (p : S → Spec) (cl : S → C) (z : S) (k : ℕ)
    (A : Submodule K V) (e : Event C) : Submodule K V :=
  let w := e.standard K p cl n
  ongoing e.up (inc (F e.who) w) (proj (F e.who) w) A (cut w (e.auxIn p cl n z) k)

def evolve (p : S → Spec) (cl : S → C) (z : S) (k : ℕ)
    (A : Submodule K V) (L : List (Event C)) : Submodule K V :=
  L.foldl (change F p cl z k) A

theorem follow {L : List (Event C)} (r : Runs p cl v L w) (z : S) (k : ℕ) :
    evolve F p cl z k (cut (F (cl z)) (v z) k) L = cut (F (cl z)) (w z) k := by
  induction L generalizing v with
  | nil =>
    rw [Runs] at r
    subst v
    rfl
  | cons e es ih =>
    rw [Runs] at r
    have hx : change F p cl z k (cut (F (cl z)) (v z) k) e =
        cut (F (cl z)) (e.advance p cl v z) k :=
      (Event.flow F r.1 z (e.standard K p cl n) k).1
    change evolve F p cl z k (change F p cl z k _ e) es = _
    rw [hx]
    exact ih r.2

theorem physical (p : S → Spec) (cl : S → C) (d : Listing C) {J : ℕ}
    (hj : 0 < J) (he : Even n) (z : S) (k : ℕ) :
    evolve F p cl z k (if k ≤ (p z).base n then ⊤ else ⊥) (schedule d n J J) =
      cut (F (cl z)) ((p z).goal n) k := by
  have h := follow F (complete p cl d hj he) z k
  by_cases hk : k ≤ (p z).base n
  · rw [ite_eq_left hk]
    rwa [cut_top (F (cl z)) (start p n z) k (fun _ => hk)] at h
  · rw [ite_eq_right hk]
    rwa [cut_bot (F (cl z)) (start p n z) k (fun _ => hk)] at h

end
end Global366.SlotEnergy.Component.Interlace
open Global366.SlotEnergy.Component.Interlace
#print axioms Event.flow
#print axioms follow
#print axioms physical
