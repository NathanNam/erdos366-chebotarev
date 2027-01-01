import LevelBatch

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

variable (T : Slots K M) (C : Clock K n) (hc : 2*n ≤ copies Z) (j : ℕ)
  (F : ℕ → ℤ) (g : Aut K) (u : Freq)

theorem initial_sum (hz : F 0 = 0) :
    (∑ a : Axis T × Fin (n+1), F ((batch T C hc j).delivered (.inl a) g u.val)) =
      ∑ i, F (C.state g 0 u i) := by
  rw [Fintype.sum_prod_type]
  change (∑ c : Axis T, ∑ _i : Fin (n+1), F ((place T (rep c)).requested
    (initial K hc) g u.val)) = _
  rw [sum_eq_single (axis T g)]
  · exact sum_congr rfl fun i _ => by rw [read_start,ite_eq_left rfl,C.start]
  · intro c _ h
    exact sum_eq_zero fun i _ => by rw [read_start,ite_eq_right (Ne.symm h),hz]
  · simp

theorem per_line (v : Move K n j) :
    let D := C.phase v.1 v.2.2.1.val v.2.2.2
    F ((batch T C hc j).delivered (.inr v) g u.val) -
    F ((batch T C hc j).displaced v g u.val) =
      if g = v.1 then F (D.after.row (traceSpec u) v.2.1) -
        F (D.before.row (traceSpec u) v.2.1) else 0 :=
  Change.change_at (C.phase v.1 v.2.2.1.val v.2.2.2) v.2.1 hc T v.1 F g u

theorem per_round (t : Fin j) (i : Fin (n+1)) :
    (∑ b : Bool, (F ((batch T C hc j).delivered (.inr (g,i,t,b)) g u.val) -
      F ((batch T C hc j).displaced (g,i,t,b) g u.val))) =
    F (C.state g (t.val+1) u i) - F (C.state g t.val u i) := by
  rw [Fintype.sum_bool,per_line,per_line]
  simp only [Clock.phase,Clock.state,Bool.false_eq_true,ite_false,ite_true]
  ring

theorem move_sum :
    (∑ v : Move K n j, (F ((batch T C hc j).delivered (.inr v) g u.val) -
      F ((batch T C hc j).displaced v g u.val))) =
    (∑ i, F (C.state g j u i)) - ∑ i, F (C.state g 0 u i) := by
  rw [Fintype.sum_prod_type,sum_eq_single g]
  · rw [Fintype.sum_prod_type,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    simp_rw [per_round]
    exact (Fin.sum_univ_eq_sum_range
      (fun t => F (C.state g (t+1) u i) - F (C.state g t u i)) j).trans
        (sum_range_sub (fun t => F (C.state g t u i)) j)
  · intro h _ hh
    exact sum_eq_zero fun v _ => by rw [per_line]; exact ite_eq_right (Ne.symm hh)
  · simp

theorem balance (hz : F 0 = 0) :
    (∑ s, F ((batch T C hc j).delivered s g u.val)) =
    (∑ i, F (C.state g j u i)) + ∑ v, F ((batch T C hc j).displaced v g u.val) := by
  have hm := move_sum T C hc j F g u
  rw [sum_sub_distrib] at hm
  rw [Fintype.sum_sum_type,initial_sum T C hc j F g u hz]
  linarith only [hm]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms initial_sum
#print axioms per_line
#print axioms per_round
#print axioms move_sum
#print axioms balance
