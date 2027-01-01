import LevelEnd

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
open GainLink.Packet NumberField Finset Station
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {I J R K : Type} {k n : ℕ} [Field K] [NumberField K]

variable [Field R]

/-- A surviving scalar a enters as a, -a, ..., -a. -/
def chain (a : R) (l : Line k) := if l = none then a else -a

/-- A fresh packet only contributes its unit vector. -/
def fresh (j : Lowering I J) (t : Fin (2*k)) : Coord n (Remaining I J k) → R :=
  fun c => if c = .inr (j,some t) then 1 else 0

/-- The initial seed determines the compact row. The two surplus
columns each have coefficient -1 on the shared seed row. -/
def seed (k : ℕ) (B : I → Coord n J → R) (i : I) : Coord n (Remaining I J k) → R
  | .inl v => B i (.inl v)
  | .inr (.inl (d,_),l) => chain (if d = i then -1 else 0) l
  | .inr (.inr d,l) => chain (B i (.inr d)) l

/-- Each feed enters exactly one of its two source surplus columns. -/
def feed (k : ℕ) (i : I) (b : Bool) : Coord n (Remaining I J k) → R
  | .inl _ => 0
  | .inr (d,l) => chain (if d = .inl (i,b) then 1 else 0) l

/-- Matrix of the three fixed maps with compact row matrix B.
The seed feeds the compact matrix, the feed minus the seed
feeds each surplus sink and every sink uses fresh minus retained. -/
def expand (k : ℕ) (B : I → Coord n J → R) :
    Incoming I J k → Coord n (Remaining I J k) → R
  | .inl (i,none) => seed k B i
  | .inl (i,some (b,none)) => feed k i b
  | .inl (i,some (b,some t)) => fresh (.inl (i,b)) t
  | .inr (j,t) => fresh (.inr j) t

theorem chain_norm (a : ℂ) (l : Line k) : ‖chain a l‖ = ‖a‖ := by
  unfold chain
  split <;> simp

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.LiftChain
#print axioms chain_norm
