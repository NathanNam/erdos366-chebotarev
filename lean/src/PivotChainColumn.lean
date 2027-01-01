import PivotChainRow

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

variable {q : Incoming I J k → ℕ} {b : I → ℕ} {a : Coord n J → ℕ}
  {o : Coord n (Remaining I J k) → ℕ} (C : Cut q b a o v) (e : Active a v ≃ Active b v)

theorem col_hot (z : Groups q b a v) : v ≤ o (colsAt q b a v C.p z) := by
  rcases z with z|z|⟨i|j,h⟩|z
  · exact (C.outputs z.val.1 (some z.val.2)).mpr (.inl ⟨_,z.property,rfl⟩)
  · exact (C.outputs (.inl z.val) _).mpr (.inr ⟨.inl z.property,rfl⟩)
  · exact (C.symm i).mpr h
  · exact (C.outputs (.inr j) _).mpr (.inr ⟨h,rfl⟩)
  · exact (C.outputs (.inl (z.val,lost q v z.val)) _).mpr (.inr ⟨.inr ⟨z.property,rfl⟩,rfl⟩)

theorem col_onto (i : Coord n (Remaining I J k)) (hi : v ≤ o i) :
    ∃ z, colsAt q b a v C.p z = i := by
  rcases i with i|⟨d,l⟩
  · exact ⟨.inr (.inr (.inl ⟨.inl i,(C.symm i).mp hi⟩)),rfl⟩
  rcases (C.outputs d l).mp hi with ⟨t,ht,rfl⟩|⟨hs,rfl⟩
  · exact ⟨.inl ⟨(d,t),ht⟩,rfl⟩
  rcases d with ⟨i,r⟩|j
  · rcases hs with ha|⟨hm,rfl⟩
    · exact ⟨.inr (.inl ⟨(i,r),ha⟩),rfl⟩
    · exact ⟨.inr (.inr (.inr ⟨i,hm⟩)),rfl⟩
  · exact ⟨.inr (.inr (.inl ⟨.inr j,hs⟩)),rfl⟩

def colsEquiv [Fintype I] [Fintype J] (C : Cut q b a o v)
    (e : Active a v ≃ Active b v) (f : Active o v ≃ Active q v) :
    Groups q b a v ≃ Active o v :=
  Equiv.ofBijective (fun z => ⟨_,col_hot C z⟩) (by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_,Fintype.card_congr ((rowsEquiv C e).trans f.symm)⟩
    intro i
    obtain ⟨z,h⟩ := col_onto C i.val i.property
    exact ⟨z,Subtype.ext h⟩)

end Census.Pivot
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.Pivot.col_hot
#print axioms Census.Pivot.col_onto
#print axioms Census.Pivot.colsEquiv
