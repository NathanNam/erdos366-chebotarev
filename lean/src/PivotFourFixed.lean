import PivotFourAttach

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
open GainLink.Packet GainLink NumberField Finset Interlace Station Chain LiftChain Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
variable {I J F G H : Type} {n k v : ℕ}

/-- A factorization genuinely using all four row and column groups. -/
def FourNonempty [Fintype I] (A : Matrix I I ℂ) (Z : Matrix J J ℂ) : Prop :=
  Nonempty I ∧ ∃ (F G H : Type) (_ : Fintype F) (_ : Fintype G) (_ : Fintype H),
    Nonempty F ∧ Nonempty G ∧ Nonempty H ∧ FourOn F G H A Z

theorem FourNonempty.four [Fintype I] {A : Matrix I I ℂ} {Z : Matrix J J ℂ}
    (h : FourNonempty A Z) : Four A Z := by
  obtain ⟨_,F,G,H,ff,fg,fh,_,_,_,h⟩ := h
  exact h.four

namespace Pivot
variable [Fintype I] [Fintype J]

theorem four_nonempty
    {a : Coord n J → ℕ} {b : I → ℕ} {o : Coord n (Remaining I J k) → ℕ}
    {q : Incoming I J k → ℕ}
    (R : I → Coord n J → ℂ)
    (e : Active a v ≃ Active b v) (f : Active o v ≃ Active q v)
    (p : Lowering I J → Line k)
    (r : Groups q b a v ≃ Active q v)
    (t : Groups q b a v ≃ Active o v)
    (hr : ∀ z, (r z).val = rowsAt q b a v e z)
    (ht : ∀ z, (t z).val = colsAt q b a v p z)
    (nf : Nonempty (Fresh q v)) (ng : Nonempty (Feeds q v))
    (ni : Nonempty (Active a v)) (nh : Nonempty (ShortSeeds q b v)) :
    FourNonempty (slice R e) (slice (expand k R) f) :=
  ⟨ni,Fresh q v,Feeds q v,ShortSeeds q b v,inferInstance,inferInstance,inferInstance,
    nf,ng,nh,four_on_order R e f p r t hr ht⟩

end Pivot

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
#print axioms FourNonempty.four
#print axioms Pivot.four_nonempty
