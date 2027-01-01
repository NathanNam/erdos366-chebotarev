import LevelPair

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

/-- A path of clipping windows per automorphism. The intermediate window
keeps the old lower and new upper endpoint. -/
structure Clock (K : Type) [Field K] [NumberField K] (n : ℕ) where
  atRound : Aut K → ℕ → Window n
  zero : ∀ g, atRound g 0 = ⟨0,0,Nat.zero_le _⟩

namespace Clock
variable (C : Clock K n)

def mid (g : Aut K) (t : ℕ) : Window n :=
  ⟨(C.atRound g t).lo,(C.atRound g (t+1)).hi,(C.atRound g (t+1)).bound⟩

def phase (g : Aut K) (t : ℕ) (up : Bool) : Change n :=
  if up then ⟨C.atRound g t,C.mid g t,true,rfl⟩
  else ⟨C.mid g t,C.atRound g (t+1),false,rfl⟩

def state (g : Aut K) (t : ℕ) (u : Freq) := (C.atRound g t).row (traceSpec u)

theorem start (g : Aut K) (u : Freq) (i : Fin (n+1)) :
    C.state g 0 u i = (traceSpec u).base n := by
  rw [state,C.zero,Window.row]; exact congrFun ((traceSpec u).start n) i

/-- One clipped increase at the chosen automorphism only. -/
def first (n H : ℕ) (hH : H ≤ n/2) (h : Aut K) : Clock K n where
  atRound g t := if 0 < t ∧ g = h then ⟨0,H,hH⟩ else ⟨0,0,Nat.zero_le _⟩
  zero g := by simp

/-- The complete equal-envelope schedule, held fixed after round j. -/
def all (K : Type) [Field K] [NumberField K] (n j : ℕ) : Clock K n where
  atRound _ t :=
    let a := min (Interlace.mesh n j t) (n/2)
    ⟨a,a,min_le_right _ _⟩
  zero _ := by simp [Interlace.mesh]

theorem endpoint {j : ℕ} (hj : 0 < j) (he : Even n) (g : Aut K) (u : Freq) :
    (all K n j).state g j u =
      fun i => Global366.Orders.order n (orderAt (1/u.val)) (Trace.cut 192 u.val).toNat i.val := by
  simp only [all,state,mesh_end n j hj,min_self]
  exact (traceSpec u).finish n he

theorem round_at {j t : ℕ} (hj : 0 < j) (ht : t ≤ j) (g : Aut K) :
    ((all K n j).atRound g t).lo = Interlace.mesh n j t ∧
    ((all K n j).atRound g t).hi = Interlace.mesh n j t := by
  have hh := mesh_mono n j ht
  rw [mesh_end n j hj] at hh
  exact ⟨min_eq_left hh,min_eq_left hh⟩
end Clock

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Clock.start
#print axioms Clock.endpoint
#print axioms Clock.round_at
