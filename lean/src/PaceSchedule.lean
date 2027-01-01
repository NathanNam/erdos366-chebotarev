import PaceRun

/-! Both phases in each round, with arbitrary independent class orders.
The floor mesh may repeat adjacent endpoints. -/
namespace Global366.SlotEnergy.Component.Interlace
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {S C : Type} {n : ℕ} {p : S → Spec} {cl : S → C} {v w : State S n}

structure Listing (C : Type) where
  seq : ℕ → Bool → List C
  unique : ∀ j b, (seq j b).Nodup
  full : ∀ j b c, c ∈ seq j b

def canonical (C : Type) [Fintype C] : Listing C where
  seq _ _ := Finset.univ.toList
  unique _ _ := Finset.nodup_toList _
  full _ _ _ := by simp

def schedule (d : Listing C) (n J : ℕ) : ℕ → List (Event C)
  | 0 => []
  | j+1 => schedule d n J j ++
      (phase (d.seq j true) true (mesh n J j) (mesh n J (j+1)) ++
       phase (d.seq j false) false (mesh n J j) (mesh n J (j+1)))

def start (p : S → Spec) (n : ℕ) : State S n := fun z _ => (p z).base n
def goal (p : S → Spec) (n : ℕ) : State S n := fun z => (p z).goal n

theorem through (p : S → Spec) (cl : S → C) (d : Listing C) (n : ℕ) {J : ℕ} (hj : 0 < J)
    (j : ℕ) (hj' : j ≤ J) :
    Runs p cl (start p n) (schedule d n J j)
      (fun z => (p z).clip n (mesh n J j) (mesh n J j)) := by
  induction j with
  | zero =>
    rw [schedule,Runs]
    funext z
    unfold start
    simp [mesh,Spec.start]
  | succ j ih =>
    have hl := mesh_mono n J (Nat.le_succ j)
    have hh := (mesh_mono n J hj').trans_eq (mesh_end n J hj)
    have hi := phase_all p cl true hl hh (d.unique j true) (fun z => d.full j true (cl z))
    have hd := phase_all p cl false hl hh (d.unique j false) (fun z => d.full j false (cl z))
    rw [schedule]
    exact (ih (Nat.le_of_succ_le hj')).append (hi.append hd)

theorem complete (p : S → Spec) (cl : S → C) (d : Listing C) {J : ℕ}
    (hj : 0 < J) (he : Even n) :
    Runs p cl (start p n) (schedule d n J J) (goal p n) := by
  unfold goal
  simpa only [mesh_end n J hj,Spec.finish _ n he] using through p cl d n hj J le_rfl

theorem reached (p : S → Spec) (cl : S → C) (d : Listing C) {J : ℕ}
    (hj : 0 < J) (he : Even n) :
    run p cl (start p n) (schedule d n J J) = goal p n :=
  (complete p cl d hj he).done

theorem ready (p : S → Spec) (cl : S → C) (d : Listing C) {J : ℕ}
    (hj : 0 < J) (he : Even n) {A B : List (Event C)} {e : Event C}
    (hs : schedule d n J J = A ++ e::B) :
    e.Ready p cl (run p cl (start p n) A) := by
  have hr := complete p cl d hj he
  rw [hs] at hr
  exact hr.at_event

end
end Global366.SlotEnergy.Component.Interlace
open Global366.SlotEnergy.Component.Interlace
#print axioms complete
#print axioms reached
#print axioms ready
