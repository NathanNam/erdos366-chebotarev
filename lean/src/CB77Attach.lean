import BF79Context

namespace Erdos366.MarkerGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

/-- Supply a finite family of readings, retaining all earlier data.
This says nothing about the price added by the attachments. -/
theorem attach_many {α ι : Type} {u : Ultrafilter α} {T : Series u}
    {P X : α → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (Γ : Ctx T P) (H : ι → Raw T X) (x : ι → ∀ i, P i → X i) (s : Finset ι) :
    ∃ (Q : α → Type) (_ : ∀ i, Fintype (Q i)) (_ : ∀ i, Nonempty (Q i))
      (Ξ : Ctx T Q) (j : ∀ i, Q i → P i), Γ.Ext Ξ j ∧
      ∀ l ∈ s, Ξ.Supplies (H l) (fun i z => x l i (j i z)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨P,inferInstance,inferInstance,Γ,fun _ => id,Ctx.ext_refl Γ,by simp⟩
  | @insert l s _ ih =>
    obtain ⟨Q,fq,nq,Ξ,j,old,prev⟩ := ih
    let y := fun i z => x l i (j i z)
    let R := fun i => Q i × (H l).Y i
    let fr : ∀ i, Fintype (R i) := fun i => Fintype.ofFinite (R i)
    have e := Ξ.att_ext (H l) y
    refine ⟨R,fr,inferInstance,Ξ.att (H l) y,fun i z => j i z.1,old.trans e,?_⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|h
    · exact Ξ.supplies_att _ _
    · exact (prev a h).ext e

end
end Erdos366.MarkerGate
