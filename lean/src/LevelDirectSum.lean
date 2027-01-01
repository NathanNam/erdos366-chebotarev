import LevelStage

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Change
variable (D : Change n) (i : Fin (n+1)) (hc : 2*n ≤ Z) (T : Slots K M) (h : Aut K)

/-- A single need test selects each coordinate for all frequencies.
In particular, deletion of a redundant coordinate respects pairs. -/
theorem paired_change (F : ℕ → ℕ → ℝ) (g : Aut K) (u v : Freq) :
    F ((place T h).requested (D.ask i hc h true) g u.val)
      ((place T h).requested (D.ask i hc h true) g v.val) -
    F ((place T h).requested (D.ask i hc h false) g u.val)
      ((place T h).requested (D.ask i hc h false) g v.val) =
    if g = h then
      F (D.after.row (traceSpec u) i) (D.after.row (traceSpec v) i) -
      F (D.before.row (traceSpec u) i) (D.before.row (traceSpec v) i) else 0 := by
  by_cases h1 : g = h
  · subst g
    rw [ite_eq_left rfl,D.own i hc T h true u,D.own i hc T h true v,
        D.own i hc T h false u,D.own i hc T h false v]
    by_cases hh : D.need i
    · simp only [ite_eq_left hh]
      rfl
    · have he (z : Freq) : D.before.row (traceSpec z) i = D.after.row (traceSpec z) i :=
        Classical.byContradiction fun hn => hh ⟨z,hn⟩
      rw [ite_eq_right hh,ite_eq_right hh,ite_eq_right hh,ite_eq_right hh,
          he u,he v,sub_self,sub_self]
  · rw [D.away i hc T h h1 u,D.away i hc T h h1 v,sub_self,ite_eq_right h1]
end Change

namespace Direct
variable (T : Slots K M) (C : Clock K n) (hc : 2*n ≤ copies Z) (j : ℕ)
  (F : ℕ → ℕ → ℝ) (g : Aut K) (u v : Freq)

theorem initial (hz : F 0 0 = 0) :
    (∑ a : Axis T × Fin (n+1), F ((batch T C hc j).delivered (.inl a) g u.val)
      ((batch T C hc j).delivered (.inl a) g v.val)) =
      ∑ i, F (C.state g 0 u i) (C.state g 0 v i) := by
  rw [Fintype.sum_prod_type]
  change (∑ c : Axis T, ∑ _i : Fin (n+1), F
    ((place T (rep c)).requested (Exchange.initial K hc) g u.val)
    ((place T (rep c)).requested (Exchange.initial K hc) g v.val)) = _
  rw [sum_eq_single (axis T g)]
  · exact sum_congr rfl fun i _ => by rw [read_start,read_start,ite_eq_left rfl,
        ite_eq_left rfl,C.start,C.start]
  · intro c _ h
    exact sum_eq_zero fun i _ => by rw [read_start,read_start,ite_eq_right (Ne.symm h),
      ite_eq_right (Ne.symm h),hz]
  · simp

theorem per_line (w : Move K n j) :
    let D := C.phase w.1 w.2.2.1.val w.2.2.2
    F ((batch T C hc j).delivered (.inr w) g u.val)
      ((batch T C hc j).delivered (.inr w) g v.val) -
    F ((batch T C hc j).displaced w g u.val)
      ((batch T C hc j).displaced w g v.val) =
      if g = w.1 then F (D.after.row (traceSpec u) w.2.1) (D.after.row (traceSpec v) w.2.1) -
        F (D.before.row (traceSpec u) w.2.1) (D.before.row (traceSpec v) w.2.1) else 0 :=
  Change.paired_change (C.phase w.1 w.2.2.1.val w.2.2.2) w.2.1 hc T w.1 F g u v

theorem per_round (t : Fin j) (i : Fin (n+1)) :
    (∑ b : Bool, (F ((batch T C hc j).delivered (.inr (g,i,t,b)) g u.val)
      ((batch T C hc j).delivered (.inr (g,i,t,b)) g v.val) -
      F ((batch T C hc j).displaced (g,i,t,b) g u.val)
        ((batch T C hc j).displaced (g,i,t,b) g v.val))) =
    F (C.state g (t.val+1) u i) (C.state g (t.val+1) v i) -
      F (C.state g t.val u i) (C.state g t.val v i) := by
  rw [Fintype.sum_bool,per_line,per_line]
  simp only [Clock.phase,Clock.state,Bool.false_eq_true,ite_false,ite_true]
  ring

theorem move_sum :
    (∑ w : Move K n j, (F ((batch T C hc j).delivered (.inr w) g u.val)
      ((batch T C hc j).delivered (.inr w) g v.val) -
      F ((batch T C hc j).displaced w g u.val)
        ((batch T C hc j).displaced w g v.val))) =
    (∑ i, F (C.state g j u i) (C.state g j v i)) -
      ∑ i, F (C.state g 0 u i) (C.state g 0 v i) := by
  rw [Fintype.sum_prod_type,sum_eq_single g]
  · rw [Fintype.sum_prod_type,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [per_round]
    exact (Fin.sum_univ_eq_sum_range
      (fun t => F (C.state g (t+1) u i) (C.state g (t+1) v i) -
        F (C.state g t u i) (C.state g t v i)) j).trans
        (sum_range_sub (fun t => F (C.state g t u i) (C.state g t v i)) j)
  · intro h _ hh
    exact sum_eq_zero fun w _ => by rw [per_line]; exact ite_eq_right (Ne.symm hh)
  · simp

theorem balance (hz : F 0 0 = 0) :
    (∑ s, F ((batch T C hc j).delivered s g u.val)
      ((batch T C hc j).delivered s g v.val)) -
    (∑ w, F ((batch T C hc j).displaced w g u.val)
      ((batch T C hc j).displaced w g v.val)) =
    ∑ i, F (C.state g j u i) (C.state g j v i) := by
  have hm := move_sum T C hc j F g u v
  rw [sum_sub_distrib] at hm
  rw [Fintype.sum_sum_type,initial T C hc j F g u v hz,add_sub_assoc,hm]
  ring

end Direct
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Change.paired_change
#print axioms Direct.initial
#print axioms Direct.per_line
#print axioms Direct.per_round
#print axioms Direct.move_sum
#print axioms Direct.balance
