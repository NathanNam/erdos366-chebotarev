import IsolateShape

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
open GainLink.Packet GainLink NumberField Finset Interlace Station Chain LiftChain Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
variable {I J F G H : Type} {n k v : ℕ}

def freshInput : Lowering I J × Fin (2*k) → Incoming I J k
  | (.inl (i,b),t) => .inl (i,some (b,some t))
  | (.inr j,t) => .inr (j,t)

def middleOut (p : Lowering I J → Line k) : Coord n J → Coord n (Remaining I J k)
  | .inl i => .inl i
  | .inr j => .inr (.inr j,p (.inr j))

def middleSign (p : Lowering I J → Line k) : Coord n J → Bool
  | .inl _ => false
  | .inr j => (p (.inr j)).isSome

variable (R : I → Coord n J → ℂ) (p : Lowering I J → Line k)

theorem expand_freshInput (x : Lowering I J × Fin (2*k)) (a : Coord n (Remaining I J k)) :
    expand k R (freshInput x) a = if a = .inr (x.1,some x.2) then 1 else 0 := by
  rcases x with ⟨⟨i,b⟩|j,t⟩ <;> rfl

theorem expand_feed_middle (y : I × Bool) (j : Coord n J) :
    expand k R (.inl (y.1,some (y.2,none))) (middleOut p j) = 0 := by
  cases j with
  | inl _ => rfl
  | inr d =>
    simp [middleOut,expand,LiftChain.feed,LiftChain.chain]

theorem expand_seed_middle (i : I) (j : Coord n J) :
    expand k R (.inl (i,none)) (middleOut p j) =
      R i j * (if middleSign p j then -1 else 1) := by
  cases j with
  | inl d => simp [middleOut,middleSign,expand,LiftChain.seed]
  | inr d =>
    cases h : p (.inr d) <;> simp [middleOut,middleSign,h,expand,LiftChain.seed,LiftChain.chain]

theorem expand_feed_surplus (i j : I × Bool) :
    expand k R (.inl (i.1,some (i.2,none))) (.inr (.inl j,p (.inl j))) =
      if j = i then (if (p (.inl i)).isSome then -1 else 1) else 0 := by
  by_cases he : j = i
  · subst j
    cases h : p (.inl i) <;> simp [expand,LiftChain.feed,LiftChain.chain]
  · simp [expand,LiftChain.feed,LiftChain.chain,he]

theorem expand_seed_surplus (miss : I → Bool) (i j : I) :
    expand k R (.inl (i,none)) (.inr (.inl (j,miss j),p (.inl (j,miss j)))) =
      if i = j then (if (p (.inl (i,miss i))).isNone then -1 else 1) else 0 := by
  by_cases he : i = j
  · subst j
    cases h : p (.inl (i,miss i)) <;> simp [expand,LiftChain.seed,LiftChain.chain]
  · simp [expand,LiftChain.seed,LiftChain.chain,he,Ne.symm he]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
#print axioms expand_freshInput
#print axioms expand_feed_middle
#print axioms expand_seed_middle
#print axioms expand_feed_surplus
#print axioms expand_seed_surplus
