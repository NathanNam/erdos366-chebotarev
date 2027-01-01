import LevelStage

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

variable (T : Slots K M) (n : ℕ) (t : Fin j) (h : Aut K) (b : Bool)

def action : Event (Aut K) :=
  ⟨h,b,Interlace.mesh n j t.val,Interlace.mesh n j (t.val+1)⟩

def mask (h : Aut K) (g : Aut K) := axis T g = axis T h

def spec (T : Slots K M) (h : Aut K) := profile (mask T h)

theorem owner_spec (u : Freq) : spec T h (h,u) = traceSpec u := by
  simp [spec,profile,mask]

theorem phase_input (hj : 0 < j) (u : Freq) :
    (action n t h b).input (spec T h) n (h,u) =
      ((Clock.all K n j).phase h t.val b).before.row (traceSpec u) := by
  have h1 := Clock.round_at (n:=n) hj (Nat.le_of_lt t.isLt) h
  have h2 := Clock.round_at (n:=n) hj (show t.val+1 ≤ j from t.isLt) h
  funext i
  cases b <;> simp [Event.input,action,owner_spec,Clock.phase,Clock.mid,Window.row,h1,h2]

theorem phase_output (hj : 0 < j) (u : Freq) :
    (action n t h b).output (spec T h) n (h,u) =
      ((Clock.all K n j).phase h t.val b).after.row (traceSpec u) := by
  have h1 := Clock.round_at (n:=n) hj (Nat.le_of_lt t.isLt) h
  have h2 := Clock.round_at (n:=n) hj (show t.val+1 ≤ j from t.isLt) h
  funext i
  cases b <;> simp [Event.output,action,owner_spec,Clock.phase,Clock.mid,Window.row,h1,h2]

theorem selects (hj : 0 < j) (i : Fin (n+1)) :
    (action n t h b).Selected (spec T h) label n i ↔
      ((Clock.all K n j).phase h t.val b).need i := by
  constructor
  · rintro ⟨⟨g,u⟩,hgl,hx⟩
    change g = h at hgl
    subst g
    rw [phase_input T n t h b hj,phase_output T n t h b hj] at hx
    exact ⟨u,hx⟩
  · rintro ⟨u,hu⟩
    exact ⟨(h,u),rfl,by rw [phase_input T n t h b hj,phase_output T n t h b hj]; exact hu⟩

theorem phase_guard (hj : 0 < j) (g : Aut K) (u : Freq) :
    (action n t h b).exterior (spec T h) n (g,u) =
    if axis T g = axis T h then
      ((Clock.all K n j).phase h t.val b).guardAt (traceSpec u) else 0 := by
  have h1 := Clock.round_at (n:=n) hj (Nat.le_of_lt t.isLt) h
  have h2 := Clock.round_at (n:=n) hj (show t.val+1 ≤ j from t.isLt) h
  by_cases hw : axis T g = axis T h
  · cases b <;> simp [Event.exterior,action,spec,profile,mask,hw,Clock.phase,Clock.mid,
      Change.guardAt,h1,h2]
  · cases b <;> simp [Event.exterior,action,spec,profile,mask,hw,Interlace.quiet,
      Spec.bottom,Spec.ceiling,Spec.base]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms phase_input
#print axioms phase_output
#print axioms selects
#print axioms phase_guard
