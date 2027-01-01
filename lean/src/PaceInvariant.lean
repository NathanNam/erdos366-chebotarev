import PaceSpace

/-! Each prefix of the actual schedule, without assuming that it ends
at a round boundary. This includes nonconstant lists in different bases. -/
namespace Global366.SlotEnergy.Component.Interlace
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {S C : Type} {n : ℕ} {p : S → Spec} {cl : S → C} {v w : State S n}
open Module Exterior
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (F : C → Basis (Fin (n+1)) K V)

theorem Runs.prefix_run {A B : List (Event C)} (r : Runs p cl v (A++B) w) :
    Runs p cl v A (run p cl v A) := by
  induction A generalizing v with
  | nil => rfl
  | cons e es ih =>
    rw [List.cons_append,Runs] at r
    rw [Runs]
    exact ⟨r.1,ih r.2⟩

theorem Runs.monotone {L : List (Event C)} (r : Runs p cl v L w)
    (h : ∀ z, Monotone (v z)) (z : S) : Monotone (w z) := by
  induction L generalizing v with
  | nil =>
    rw [Runs] at r
    subst v
    exact h z
  | cons e es ih =>
    rw [Runs] at r
    apply ih r.2
    intro u
    by_cases hu : cl u = e.who
    · rw [Event.advance_own r.1 hu]
      exact (p u).sorted _ _ _
    · rw [Event.advance_away r.1 hu]
      exact h u

theorem prefix_levels (p : S → Spec) (cl : S → C) (d : Listing C)
    {J : ℕ} (hj : 0 < J) (he : Even n) {A B : List (Event C)}
    (hs : schedule d n J J = A ++ B) (z : S) (k : ℕ) :
    Monotone (run p cl (start p n) A z) ∧
    evolve F p cl z k (if k ≤ (p z).base n then ⊤ else ⊥) A =
      cut (F (cl z)) (run p cl (start p n) A z) k := by
  have hr := complete p cl d hj he
  rw [hs] at hr
  have hp := hr.prefix_run
  refine ⟨hp.monotone (fun _ _ _ _ => le_rfl) z,?_⟩
  have hx := follow F hp z k
  by_cases h : k ≤ (p z).base n
  · rw [ite_eq_left h]
    rwa [cut_top (F (cl z)) (start p n z) k (fun _ => h)] at hx
  · rw [ite_eq_right h]
    rwa [cut_bot (F (cl z)) (start p n z) k (fun _ => h)] at hx

theorem every_other (p : S → Spec) (cl : S → C) (d : Listing C)
    {J : ℕ} (hj : 0 < J) (he : Even n) {A B : List (Event C)} {e : Event C}
    (hs : schedule d n J J = A ++ e::B) (z : S) (hz : cl z ≠ e.who) (k : ℕ) :
    let a := F (cl z)
    let b := e.standard K p cl n
    let q := run p cl (start p n) A z
    let m := e.auxIn p cl n z
    if e.up then Increase a b q m (inc (F e.who) b) k
    else Decrease a b q m (proj (F e.who) b) k :=
  Event.other_piece (ready p cl d hj he hs) hz (F (cl z)) (e.standard K p cl n)
    (inc (F e.who) _) (proj (F e.who) _) k

end
end Global366.SlotEnergy.Component.Interlace
open Global366.SlotEnergy.Component.Interlace
#print axioms prefix_levels
#print axioms every_other
