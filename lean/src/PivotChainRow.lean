import PivotChainBase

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

include C in
theorem row_hot (z : Groups q b a v) : v ≤ q (rowsAt q b a v e z) := by
  rcases z with z|z|z|z
  · exact z.property
  · exact z.property
  · exact ((C.complete _).mp (e z).property).1
  · exact z.property.1

theorem fresh_tag (i : I) (r : Bool) (d : Lowering I J) (t : Fin (2*k)) :
    freshIx d t ≠ seedIx i ∧ freshIx d t ≠ feedIx i r := by
  cases d <;> simp [freshIx,seedIx,feedIx]

theorem fresh_inj {d d' : Lowering I J} {t t' : Fin (2*k)}
    (h : freshIx d t = freshIx d' t') : d = d' ∧ t = t' := by
  rcases d with ⟨i,r⟩|l <;> rcases d' with ⟨j,u⟩|m <;> simp [freshIx] at h ⊢ <;> tauto

theorem row_onto (q : Incoming I J k → ℕ) (i : Incoming I J k) (hi : v ≤ q i) :
    ∃ z, rowsAt q b a v e z = i := by
  rcases i with ⟨i,_|⟨r,_|t⟩⟩|⟨j,t⟩
  · by_cases h : v ≤ b i
    · obtain ⟨z,hz⟩ := e.surjective ⟨i,h⟩
      exact ⟨.inr (.inr (.inl z)),congrArg (fun y : Active b v => seedIx (k:=k) (J:=J) y.val) hz⟩
    · exact ⟨.inr (.inr (.inr ⟨i,hi,h⟩)),rfl⟩
  · exact ⟨.inr (.inl ⟨(i,r),hi⟩),rfl⟩
  · exact ⟨.inl ⟨(.inl (i,r),t),hi⟩,rfl⟩
  · exact ⟨.inl ⟨(.inr j,t),hi⟩,rfl⟩

theorem row_inj (q : Incoming I J k → ℕ) : Function.Injective (rowsAt q b a v e) := by
  have hs (z : Active a v) (w : ShortSeeds q b v) : (e z).val ≠ w.val := by
    intro he
    exact w.property.2 (he ▸ (e z).property)
  have ht (d : Lowering I J) (t : Fin (2*k)) (i : I) : freshIx d t ≠ seedIx i :=
    (fresh_tag i false d t).1
  have hu (d : Lowering I J) (t : Fin (2*k)) (i : I) (r : Bool) : freshIx d t ≠ feedIx i r :=
    (fresh_tag i r d t).2
  rintro (z|z|z|z) (w|w|w|w) h <;> simp only [rowsAt] at h
  · exact congrArg Sum.inl (Subtype.ext (Prod.ext (fresh_inj h).1 (fresh_inj h).2))
  · exact False.elim (hu _ _ _ _ h)
  · exact False.elim (ht _ _ _ h)
  · exact False.elim (ht _ _ _ h)
  · exact False.elim (hu _ _ _ _ h.symm)
  · simp [feedIx] at h
    rw [show z = w from Subtype.ext (Prod.ext h.1 h.2)]
  · simp [feedIx,seedIx] at h
  · simp [feedIx,seedIx] at h
  · exact False.elim (ht _ _ _ h.symm)
  · simp [feedIx,seedIx] at h
  · simp only [seedIx,Sum.inl.injEq,Prod.mk.injEq,and_true] at h
    rw [e.injective (Subtype.ext h)]
  · simp [seedIx] at h
    exact False.elim (hs z w h)
  · exact False.elim (ht _ _ _ h.symm)
  · simp [feedIx,seedIx] at h
  · simp [seedIx] at h
    exact False.elim (hs w z h.symm)
  · simp only [seedIx,Sum.inl.injEq,Prod.mk.injEq,and_true] at h
    rw [show z = w from Subtype.ext h]

def rowsEquiv (C : Cut q b a o v) (e : Active a v ≃ Active b v) :
    Groups q b a v ≃ Active q v :=
  Equiv.ofBijective (fun z => ⟨_,row_hot C e z⟩) (by
    constructor
    · exact fun _ _ h => row_inj e q (congrArg Subtype.val h)
    · intro i
      obtain ⟨z,h⟩ := row_onto e q i.val i.property
      exact ⟨z,Subtype.ext h⟩)

end Census.Pivot
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Census.Pivot.row_hot
#print axioms Census.Pivot.fresh_tag
#print axioms Census.Pivot.fresh_inj
#print axioms Census.Pivot.row_inj
#print axioms Census.Pivot.row_onto
#print axioms Census.Pivot.rowsEquiv
