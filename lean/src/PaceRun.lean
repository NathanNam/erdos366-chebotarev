import PaceEvent

/-! Runs is a check on the actual iterates of max/min starting from v.
There is no existential state between steps. -/
namespace Global366.SlotEnergy.Component.Interlace
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {S C : Type} {n : ℕ} {p : S → Spec} {cl : S → C} {v w : State S n}

def run (p : S → Spec) (cl : S → C) (v : State S n) (L : List (Event C)) :=
  L.foldl (fun a e => e.advance p cl a) v

def Runs (p : S → Spec) (cl : S → C) : State S n → List (Event C) → State S n → Prop
  | a, [], b => a = b
  | a, e :: es, b => e.Ready p cl a ∧ Runs p cl (e.advance p cl a) es b

theorem Runs.append {A B : List (Event C)} {u : State S n}
    (hA : Runs p cl u A v) (hB : Runs p cl v B w) : Runs p cl u (A++B) w := by
  induction A generalizing u with
  | nil =>
    rw [Runs] at hA
    subst u
    exact hB
  | cons e es ih =>
    rw [Runs] at hA
    rw [List.cons_append,Runs]
    exact ⟨hA.1,ih hA.2⟩

theorem Runs.done {L : List (Event C)} (r : Runs p cl v L w) :
    run p cl v L = w := by
  induction L generalizing v with
  | nil => exact r
  | cons e es ih =>
    rw [Runs] at r
    exact ih r.2

theorem Runs.at_event {A B : List (Event C)} {e : Event C}
    (r : Runs p cl v (A++e::B) w) : e.Ready p cl (run p cl v A) := by
  induction A generalizing v with
  | nil =>
    rw [List.nil_append,Runs] at r
    exact r.1
  | cons x xs ih =>
    rw [List.cons_append,Runs] at r
    exact ih r.2

def phase (cs : List C) (up : Bool) (l h : ℕ) : List (Event C) :=
  cs.map fun c => ⟨c,up,l,h⟩

def pending (p : S → Spec) (cl : S → C) (n : ℕ) (cs : List C) (up : Bool) (l h : ℕ) :
    State S n := fun z =>
  if cl z ∈ cs then (p z).clip n l (if up then l else h)
  else (p z).clip n (if up then l else h) h

theorem phase_step (p : S → Spec) (cl : S → C) (up : Bool) {l h : ℕ}
    (hl : l ≤ h) (hh : h ≤ n/2) {cs : List C} (hd : cs.Nodup) :
    Runs p cl (pending p cl n cs up l h) (phase cs up l h)
      (fun z => (p z).clip n (if up then l else h) h) := by
  induction cs with
  | nil =>
    simp only [phase,List.map_nil,Runs]
    funext z
    simp [pending]
  | cons c cs ih =>
    obtain ⟨hne,hd'⟩ := List.nodup_cons.mp hd
    let e : Event C := ⟨c,up,l,h⟩
    have r : e.Ready p cl (pending p cl n (c::cs) up l h) := by
      refine ⟨hl,hh,?_,?_⟩
      · intro z hz
        change cl z = c at hz
        simp [pending,hz,e,Event.input]
      · intro z _ i
        cases hu : up
        · simp only [e,hu,Event.exterior,pending,Bool.false_eq_true,ite_false]
          split <;> exact ((p z).inside _ _ _ _).2
        · simp only [e,hu,Event.exterior,pending,ite_true]
          split <;> exact ((p z).inside _ _ _ _).1
    have hx : e.advance p cl (pending p cl n (c::cs) up l h) =
        pending p cl n cs up l h := by
      funext z
      by_cases hz : cl z = c
      · rw [Event.advance_own r hz]
        simp [pending,hz,hne,Event.output,e]
      · rw [Event.advance_away r hz]
        simp [pending,hz]
    change Runs p cl _ (e :: phase cs up l h) _
    rw [Runs,hx]
    exact ⟨r,ih hd'⟩

theorem phase_all (p : S → Spec) (cl : S → C) (up : Bool) {l h : ℕ}
    (hl : l ≤ h) (hh : h ≤ n/2) {cs : List C} (hd : cs.Nodup) (ha : ∀ z, cl z ∈ cs) :
    Runs p cl (fun z => (p z).clip n l (if up then l else h)) (phase cs up l h)
      (fun z => (p z).clip n (if up then l else h) h) := by
  have hr := phase_step p cl up hl hh hd
  have he : pending p cl n cs up l h = fun z => (p z).clip n l (if up then l else h) := by
    funext z
    simp [pending,ha]
  rwa [he] at hr

end
end Global366.SlotEnergy.Component.Interlace
open Global366.SlotEnergy.Component.Interlace
#print axioms Runs.at_event
#print axioms phase_all
