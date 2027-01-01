import LevelPair

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Change
variable (D : Change n) (i : Fin (n+1)) (hc : 2*n ≤ Z) (T : Slots K M) (h : Aut K)

theorem own (supply : Bool) (u : Freq) :
    (place T h).requested (D.ask i hc h supply) h u.val =
      if D.need i then D.line i supply (traceSpec u) else 0 := by
  unfold requested
  by_cases hw : ∃ a, (place T h).hit a h u.val
  · obtain ⟨a,ha⟩ := hw
    have hh : a.1 = true := (place T h).side_eq h ha.1 (center T h)
    rw [core_on ha]
    cases hd : D.up <;> simp [Ask.goal,ask,pick,hd,hh,view_eq (u:=u) ha]
  · push Not at hw
    rw [core_off hw,missed (u:=u) ⟨true,center T h⟩ hw]
    simp [line,Window.row,Spec.clip,Spec.ceiling,Spec.bottom,Spec.base,Interlace.quiet]

theorem off_class (supply : Bool) {g : Aut K} (hg : g ≠ h) (u : Freq)
    {a : Port} (ha : (place T h).hit a g u.val) :
    (place T h).requested (D.ask i hc h supply) g u.val =
      if D.need i then D.guardAt (traceSpec u) else 0 := by
  unfold requested
  rw [core_on ha]
  cases hd : D.up <;> simp [Ask.goal,ask,pick,hd,hg,view_eq (u:=u) ha]

theorem away {g : Aut K} (hg : g ≠ h) (u : Freq) :
    (place T h).requested (D.ask i hc h true) g u.val =
    (place T h).requested (D.ask i hc h false) g u.val := by
  unfold requested
  by_cases hw : ∃ a, (place T h).hit a g u.val
  · obtain ⟨a,ha⟩ := hw
    rw [core_on ha,core_on ha]
    cases hd : D.up <;> simp [Ask.goal,ask,pick,hd,hg]
  · push Not at hw
    rw [core_off hw,core_off hw]

theorem change_at (F : ℕ → ℤ) (g : Aut K) (u : Freq) :
    F ((place T h).requested (D.ask i hc h true) g u.val) -
    F ((place T h).requested (D.ask i hc h false) g u.val) =
    if g = h then F (D.after.row (traceSpec u) i) - F (D.before.row (traceSpec u) i) else 0 := by
  by_cases h1 : g = h
  · subst g
    rw [ite_eq_left rfl,D.own i hc T h true u,D.own i hc T h false u]
    by_cases hh : D.need i
    · rw [ite_eq_left hh,ite_eq_left hh]; rfl
    · have he : D.before.row (traceSpec u) i = D.after.row (traceSpec u) i :=
        Classical.byContradiction fun hn => hh ⟨u,hn⟩
      rw [ite_eq_right hh,ite_eq_right hh,he,sub_self,sub_self]
  · rw [D.away i hc T h h1 u,sub_self,ite_eq_right h1]
end Change

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Change.own
#print axioms Change.away
#print axioms Change.change_at
#print axioms Change.off_class
