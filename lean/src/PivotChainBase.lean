import IsolateShape

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

namespace Census.Pivot
open Chain
variable {I J : Type} {k v : ℕ}

def seedIx (i : I) : Incoming I J k := .inl (i,none)
def feedIx (i : I) (b : Bool) : Incoming I J k := .inl (i,some (b,none))
def freshIx (d : Lowering I J) (t : Fin (2*k)) : Incoming I J k :=
  match d with
  | .inl (i,b) => .inl (i,some (b,some t))
  | .inr j => .inr (j,t)

def extra (p : Lowering I J → Line k) (d : Lowering I J) : Coord n (Remaining I J k) :=
  .inr (d,p d)

def middle (p : Lowering I J → Line k) : Coord n J → Coord n (Remaining I J k)
  | .inl i => .inl i
  | .inr j => extra p (.inr j)

variable (q : Incoming I J k → ℕ) (b : I → ℕ) (a : Coord n J → ℕ)
  (o : Coord n (Remaining I J k) → ℕ) (v : ℕ)
def live (d : Lowering I J) (t : Fin (2*k)) := v ≤ q (freshIx d t)
def missing (i : I) := v ≤ q (seedIx i) ∧ ¬ v ≤ b i
def lost (i : I) : Bool := decide (v ≤ q (feedIx i false))

def sent (d : Lowering I J) : Prop :=
  match d with
  | .inl (i,r) => v ≤ q (feedIx i r) ∨ (missing q b v i ∧ r = lost q v i)
  | .inr j => v ≤ a (.inr j)

structure Cut (q : Incoming I J k → ℕ) (b : I → ℕ) (a : Coord n J → ℕ)
    (o : Coord n (Remaining I J k) → ℕ) (v : ℕ) where
  p : Lowering I J → Line k
  complete : ∀ i, v ≤ b i ↔ v ≤ q (seedIx i) ∧ ∀ r, v ≤ q (feedIx i r)
  inactive : ∀ d t, live q v d t → p d ≠ some t
  earlier : ∀ d t, (∀ s, p d = some s → t < s) → live q v d t
  symm : ∀ i, v ≤ o (.inl i) ↔ v ≤ a (.inl i)
  outputs : ∀ d l, v ≤ o (.inr (d,l)) ↔
    (∃ t, live q v d t ∧ l = some t) ∨ (sent q b a v d ∧ l = p d)

abbrev Fresh := {z : Lowering I J × Fin (2*k) // live q v z.1 z.2}
abbrev Feeds := {z : I × Bool // v ≤ q (feedIx z.1 z.2)}
abbrev ShortSeeds := {i : I // missing q b v i}
abbrev Groups := Fresh q v ⊕ Feeds q v ⊕ Active a v ⊕ ShortSeeds q b v

def rowsAt (e : Active a v ≃ Active b v) : Groups q b a v → Incoming I J k
  | .inl z => freshIx z.val.1 z.val.2
  | .inr (.inl z) => feedIx z.val.1 z.val.2
  | .inr (.inr (.inl z)) => seedIx (e z).val
  | .inr (.inr (.inr z)) => seedIx z.val

def colsAt (p : Lowering I J → Line k) : Groups q b a v → Coord n (Remaining I J k)
  | .inl z => .inr (z.val.1,some z.val.2)
  | .inr (.inl z) => extra p (.inl z.val)
  | .inr (.inr (.inl z)) => middle p z.val
  | .inr (.inr (.inr z)) => extra p (.inl (z.val,lost q v z.val))

theorem absent (i : I) (h : missing q b v i)
    (hc : v ≤ b i ↔ v ≤ q (seedIx i) ∧ ∀ r, v ≤ q (feedIx i r)) :
    ¬ v ≤ q (feedIx i (lost q v i)) := by
  unfold lost
  by_cases ht : v ≤ q (feedIx i false)
  · simp only [decide_eq_true ht]
    exact fun he => h.2 (hc.mpr ⟨h.1,by rintro (_|_) <;> assumption⟩)
  · simp [ht]

end Census.Pivot
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.Pivot.absent
