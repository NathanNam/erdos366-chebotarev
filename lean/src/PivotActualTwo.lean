import IsolateShape

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 2700
variable {K : Type} [Field K] [NumberField K] {M Z : ℕ} {X : ℝ}

def two : Freq := ⟨2,by norm_num⟩

theorem two_spec : traceSpec two = (⟨2,2,1,by decide,by decide⟩ : Spec) := by
  have he : Trace.cut 192 2 = 1 := by
    norm_num [Trace.cut,Trace.raw,Trace.first,Trace.second,Trace.carry]
  have ho : orderAt (1/2) = 2 := by norm_num [orderAt]
  simp [traceSpec,two,he]
  simpa using ho

theorem cap_eq : copies (dyad (2*2)) = 7 := by decide

theorem hit_two {A : Station K M} {g : Aut K} (h : ∃ b, A.side g b) :
    ∃ a, A.hit a g 2 := by
  by_contra! hn
  have hh := missed (u:=two) h hn
  rw [two_spec] at hh
  exact (show (2:ℕ) ≠ 0 by decide) (congrArg Spec.a hh)

def dropWindow (g : Aut K) := (Clock.all K 2 1).phase g 0 false

theorem change_two (g : Aut K) :
    (dropWindow g).before.row (traceSpec two) 0 = 2 ∧
    (dropWindow g).after.row (traceSpec two) 0 = 0 ∧
    (dropWindow g).guardAt (traceSpec two) = 4 := by
  rw [two_spec]
  exact ⟨rfl,rfl,rfl⟩

theorem drop_needed (g : Aut K) : (dropWindow g).need 0 := by
  refine ⟨two,?_⟩
  rw [(change_two g).1,(change_two g).2.1]
  decide

theorem prime_floor (T : Slots K M) : 197 ≤ M := by
  have hl := T.large
  have hp := T.prime
  by_contra! hn
  interval_cases M <;> revert hp <;> decide

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Actual
#print axioms two_spec
#print axioms cap_eq
#print axioms hit_two
#print axioms change_two
#print axioms drop_needed
#print axioms prime_floor
