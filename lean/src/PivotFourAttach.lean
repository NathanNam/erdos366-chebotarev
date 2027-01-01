import PivotFourMaps
import PivotChainBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
open GainLink.Packet GainLink NumberField Finset Interlace Station Chain LiftChain Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
variable {I J F G H : Type} {n k v : ℕ}

namespace Pivot


theorem fresh_explicit (d : Lowering I J) (t : Fin (2*k)) :
    freshIx d t = freshInput (d,t) := by
  rcases d with ⟨i,b⟩|j <;> rfl

theorem middle_explicit (p : Lowering I J → Line k) (i : Coord n J) :
    middle p i = middleOut p i := by cases i <;> rfl

variable [Fintype J]

theorem four_on_order
    {a : Coord n J → ℕ} {b : I → ℕ} {o : Coord n (Remaining I J k) → ℕ}
    {q : Incoming I J k → ℕ}
    (R : I → Coord n J → ℂ)
    (e : Active a v ≃ Active b v) (f : Active o v ≃ Active q v)
    (p : Lowering I J → Line k)
    (r : Groups q b a v ≃ Active q v)
    (t : Groups q b a v ≃ Active o v)
    (hr : ∀ z, (r z).val = rowsAt q b a v e z)
    (ht : ∀ z, (t z).val = colsAt q b a v p z) :
    FourOn (Fresh q v) (Feeds q v) (ShortSeeds q b v) (slice R e) (slice (expand k R) f) := by
  refine four_of_maps R e f (F:=Fresh q v) (G:=Feeds q v) (H:=ShortSeeds q b v)
    Subtype.val Subtype.val Subtype.val (lost q v) p r t ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro z
    exact (hr _).trans (fresh_explicit z.val.1 z.val.2)
  · exact fun z => hr (.inr (.inl z))
  · exact fun z => hr (.inr (.inr (.inl z)))
  · exact fun z => hr (.inr (.inr (.inr z)))
  · exact fun z => ht (.inl z)
  · exact fun z => ht (.inr (.inl z))
  · intro z
    exact (ht _).trans (middle_explicit p z.val)
  · exact fun z => ht (.inr (.inr (.inr z)))

theorem four_of_order [Fintype I]
    {a : Coord n J → ℕ} {b : I → ℕ} {o : Coord n (Remaining I J k) → ℕ}
    {q : Incoming I J k → ℕ}
    (R : I → Coord n J → ℂ)
    (e : Active a v ≃ Active b v) (f : Active o v ≃ Active q v)
    (p : Lowering I J → Line k)
    (r : Groups q b a v ≃ Active q v)
    (t : Groups q b a v ≃ Active o v)
    (hr : ∀ z, (r z).val = rowsAt q b a v e z)
    (ht : ∀ z, (t z).val = colsAt q b a v p z) :
    Four (slice R e) (slice (expand k R) f) :=
  (four_on_order R e f p r t hr ht).four
end Pivot

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
#print axioms Pivot.fresh_explicit
#print axioms Pivot.middle_explicit
#print axioms Pivot.four_of_order
#print axioms Pivot.four_on_order
