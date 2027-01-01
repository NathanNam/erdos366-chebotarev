import LevelMatch

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

variable (T : Slots K M) (n : ℕ) (t : Fin j) (h : Aut K) (b : Bool)

theorem included (d : Listing (Aut K)) :
    action n t h b ∈ schedule d n j j := by
  suffices ∀ l, t.val < l → action n t h b ∈ schedule d n j l from this j t.isLt
  intro l
  induction l with
  | zero => omega
  | succ l ih =>
    intro hl
    rw [schedule,List.mem_append]
    by_cases ht : t.val < l
    · exact Or.inl (ih ht)
    have he : l = t.val := by omega
    subst l
    right
    rw [List.mem_append]
    cases b
    · exact Or.inr (List.mem_map.mpr ⟨h,d.full t.val false h,rfl⟩)
    · exact Or.inl (List.mem_map.mpr ⟨h,d.full t.val true h,rfl⟩)

theorem installed (d : Listing (Aut K)) (hj : 0 < j) (he : Even n) :
    ∃ A B, schedule d n j j = A ++ action n t h b :: B ∧
      (action n t h b).Ready (spec T h) label
        (run (spec T h) label (Interlace.start (spec T h) n) A) ∧
      ∀ (a : (action n t h b).Aux (spec T h) label n) (g : Aut K) (u : Freq),
      (fixedBatch T n j).delivered (.inr (h,a.val,t,b)) g u.val =
        (action n t h b).auxIn (spec T h) label n (g,u) a ∧
      (fixedBatch T n j).displaced (h,a.val,t,b) g u.val =
        (action n t h b).auxOut (spec T h) label
          (run (spec T h) label (Interlace.start (spec T h) n) A) (g,u) a := by
  obtain ⟨A,B,hAB⟩ := List.append_of_mem (included n t h b d)
  have hr := Interlace.ready (spec T h) label d hj he hAB
  exact ⟨A,B,hAB,hr,fun a g u => ⟨incoming_match T n t h b hj a g u,
    outgoing_match T n t h b hj a hr g u⟩⟩

theorem padding (hj : 0 < j) (i : Fin (n+1))
    (hno : ¬ (action n t h b).Selected (spec T h) label n i) (g : Aut K) (u : Freq) :
    (fixedBatch T n j).delivered (.inr (h,i,t,b)) g u.val = 0 ∧
    (fixedBatch T n j).displaced (h,i,t,b) g u.val = 0 := by
  let D := (Clock.all K n j).phase h t.val b
  have hn : ¬ D.need i := mt (selects T n t h b hj i).mpr hno
  have hz (s : Bool) :
      (place T h).requested (D.ask i (dyad_bounds (2*n)).2.1 h s) g u.val = 0 := by
    unfold requested core
    apply sum_eq_zero
    intro a _
    simp [Ask.goal,Change.ask,Change.pick,hn]
  exact ⟨hz true,hz false⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms included
#print axioms installed
#print axioms padding
