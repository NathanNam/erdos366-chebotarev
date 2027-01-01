import LevelEvent
import LevelMirror

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

variable (T : Slots K M) (n : ℕ) (t : Fin j) (h : Aut K) (b : Bool)

theorem other_axis {g : Aut K} (ha : axis T g ≠ axis T h) (R : Ask K Z) (u : Freq) :
    (place T h).requested R g u.val = 0 := by
  apply core_off
  intro a hh
  exact ha (Subtype.ext ((in_cluster T g h).mp ⟨a.1,hh.1⟩))

theorem read_action (hj : 0 < j) (a : (action n t h b).Aux (spec T h) label n)
    (supply : Bool) (g : Aut K) (u : Freq) :
    let D := (Clock.all K n j).phase h t.val b
    (place T h).requested (D.ask a.val (dyad_bounds (2*n)).2.1 h supply) g u.val =
      if g = h then
        if supply then (action n t h b).output (spec T h) n (h,u) a.val
        else (action n t h b).input (spec T h) n (h,u) a.val
      else (action n t h b).exterior (spec T h) n (g,u) := by
  have hn := (selects T n t h b hj a.val).mp a.property
  dsimp only
  by_cases hg : g = h
  · subst g
    rw [ite_eq_left rfl,Change.own,ite_eq_left hn,
      phase_input T n t h b hj,phase_output T n t h b hj]
    cases supply <;> rfl
  rw [ite_eq_right hg,phase_guard T n t h b hj]
  by_cases ha : axis T g = axis T h
  · rw [ite_eq_left ha,Change.on_neighbor T u _ _ _ hg ha supply,ite_eq_left hn]
  · rw [ite_eq_right ha,other_axis T h ha]

theorem incoming_match (hj : 0 < j) (a : (action n t h b).Aux (spec T h) label n)
    (g : Aut K) (u : Freq) :
    (fixedBatch T n j).delivered (.inr (h,a.val,t,b)) g u.val =
    (action n t h b).auxIn (spec T h) label n (g,u) a := by
  refine (read_action T n t h b hj a true g u).trans ?_
  unfold Event.auxIn Event.offer
  by_cases hg : g = h
  · subst g; rfl
  · rw [ite_eq_right hg,ite_eq_right (show label (g,u) ≠ (action n t h b).who from hg)]

theorem outgoing_match (hj : 0 < j) (a : (action n t h b).Aux (spec T h) label n)
    {v : State (Samples K) n} (hr : (action n t h b).Ready (spec T h) label v)
    (g : Aut K) (u : Freq) :
    (fixedBatch T n j).displaced (h,a.val,t,b) g u.val =
    (action n t h b).auxOut (spec T h) label v (g,u) a := by
  refine (read_action T n t h b hj a false g u).trans ?_
  rw [Event.residual hr]
  by_cases hg : g = h
  · subst g
    rw [hr.own (h,u) rfl]
    rfl
  · rw [ite_eq_right hg,ite_eq_right (show label (g,u) ≠ (action n t h b).who from hg)]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms other_axis
#print axioms read_action
#print axioms incoming_match
#print axioms outgoing_match
