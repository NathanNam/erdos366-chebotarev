import PivotFourBasic
import PivotFourStencil

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
open GainLink.Packet GainLink NumberField Finset Interlace Station Chain LiftChain Matrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4400000
variable {I J F G H : Type} {n k v : ℕ}

variable [Fintype J]

theorem four_of_maps
    {a : Coord n J → ℕ} {b : I → ℕ} {o : Coord n (Remaining I J k) → ℕ}
    {q : Incoming I J k → ℕ}
    (R : I → Coord n J → ℂ)
    (e : Active a v ≃ Active b v) (f : Active o v ≃ Active q v)
    (z : F → Lowering I J × Fin (2*k)) (y : G → I × Bool) (w : H → I)
    (miss : I → Bool) (p : Lowering I J → Line k)
    (r : (F ⊕ G ⊕ Active a v ⊕ H) ≃ Active q v)
    (t : (F ⊕ G ⊕ Active a v ⊕ H) ≃ Active o v)
    (rF : ∀ i, (r (.inl i)).val = freshInput (z i))
    (rG : ∀ i, (r (.inr (.inl i))).val = .inl ((y i).1,some ((y i).2,none)))
    (rI : ∀ i, (r (.inr (.inr (.inl i)))).val = .inl ((e i).val,none))
    (rH : ∀ i, (r (.inr (.inr (.inr i)))).val = .inl (w i,none))
    (tF : ∀ i, (t (.inl i)).val = .inr ((z i).1,some (z i).2))
    (tG : ∀ i, (t (.inr (.inl i))).val = .inr (.inl (y i),p (.inl (y i))))
    (tI : ∀ i, (t (.inr (.inr (.inl i)))).val = middleOut p i.val)
    (tH : ∀ i, (t (.inr (.inr (.inr i)))).val =
       .inr (.inl (w i,miss (w i)),p (.inl (w i,miss (w i))))) :
    FourOn F G H (slice R e) (slice (expand k R) f) := by
  have tinj : Function.Injective (fun i => (t i).val) := fun _ _ h => t.injective (Subtype.ext h)
  have rinj : Function.Injective (fun i => (r i).val) := fun _ _ h => r.injective (Subtype.ext h)
  have te (i j) : (t i).val = (t j).val ↔ i = j := tinj.eq_iff
  have re (i j) : (r i).val = (r j).val ↔ i = j := rinj.eq_iff
  refine four_of_entries (r.trans f.symm) t
    (fun i => (p (.inl (y i))).isSome) (fun j => middleSign p j.val)
    (fun i => (p (.inl (w i,miss (w i)))).isNone) ?_ ?_ ?_ ?_ ?_
  · intro i j
    simp only [slice,Matrix.of_apply,Equiv.trans_apply,Equiv.apply_symm_apply,rF,expand_freshInput,
      ← tF i,te]
    split_ifs <;> rfl
  · intro i j
    simp only [slice,Matrix.of_apply,Equiv.trans_apply,Equiv.apply_symm_apply,rG]
    rcases j with j|j|j
    · have hh := te (.inr (.inl j)) (.inr (.inl i))
      simp only [tG,Sum.inr.injEq,Prod.mk.injEq,Sum.inl.injEq] at hh
      have e' : y j = y i ↔ j = i :=
        ⟨fun h => hh.mp ⟨h,congrArg (fun z => p (.inl z)) h⟩,fun h => congrArg y h⟩
      rw [tG,expand_feed_surplus]
      simp only [e',Sum.inl.injEq]
    · rw [tI,expand_feed_middle]
      simp
    · have hh := te (.inr (.inr (.inr j))) (.inr (.inl i))
      have ne : (w j,miss (w j)) ≠ y i := by
        intro h
        have he := hh.mp (by rw [tH,tG,h])
        cases he
      rw [tH,expand_feed_surplus,ite_eq_right ne]
      simp
  · intro i j
    simp only [slice,Matrix.of_apply,Equiv.trans_apply,Equiv.apply_symm_apply,rI,tI,
      expand_seed_middle]
  · intro i j
    have hh := re (.inr (.inr (.inl i))) (.inr (.inr (.inr j)))
    have ne : (e i).val ≠ w j := by
      intro h
      have he := hh.mp (by rw [rI,rH,h])
      cases he
    simp only [slice,Matrix.of_apply,Equiv.trans_apply,Equiv.apply_symm_apply,rI,tH,
      expand_seed_surplus,ite_eq_right ne]
  · intro i j
    have hh := re (.inr (.inr (.inr i))) (.inr (.inr (.inr j)))
    simp only [rH,Sum.inl.injEq,Prod.mk.injEq,Sum.inr.injEq,and_true] at hh
    simp only [slice,Matrix.of_apply,Equiv.trans_apply,Equiv.apply_symm_apply,rH,tH,
      expand_seed_surplus,hh]

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange.Census
#print axioms four_of_maps
