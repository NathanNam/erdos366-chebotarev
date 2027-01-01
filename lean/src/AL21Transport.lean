import AL21Single

namespace Erdos366.SourceLists
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.TwoBlocks Erdos366.ManyBlocks
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.GraphLift Erdos366.Cells Erdos366.Bands
open Set MeasureTheory
variable {p : Nat.Primes} {E ι β γ : Type} [Field E] {k m n : ℕ}

/-- Restriction to the two sides preserves the same labels and rows.
The leading restrictions need only be independent within their slot. -/
theorem join_slots (P : Plan k m) (τ : ι → Layer.Slot p E) (r : ι → ℕ)
    (c : ι → Fin m → E) (J : Layer.Slot p E → Type)
    (R : ∀ t, J t → ℕ) (C : ∀ t, J t → Fin m → E)
    (f : ∀ t, Fibre τ t → J t)
    (hf : ∀ t, Function.Injective (f t))
    (hr : ∀ t z, r z.val = R t (f t z)) (hc : ∀ t z, c z.val = C t (f t z))
    (ho : ∀ t, Within P (R t) (C t)) :
    Triangular P τ r c := by
  induction P generalizing ι J with
  | one w =>
    constructor
    · intro i
      exact (hr (τ i) ⟨i,rfl⟩).trans ((ho _).1 _)
    · intro i
      have eq : (fun z : Fibre τ (τ i) => c z.val) = C (τ i) ∘ f (τ i) :=
        funext (hc (τ i))
      rw [eq]
      exact (ho _).2.comp _ (hf _)
  | @snoc k m n P w ih =>
    refine ⟨?_,?_,?_⟩
    · intro i
      have he : c i.val = C (τ i.val) (f _ ⟨i.val,rfl⟩) := hc (τ i.val) ⟨i.val,rfl⟩
      rw [he]
      exact (ho _).1 (slice τ r J R f hr k false _ ⟨i,rfl⟩)
    · intro i
      let t := τ i.val
      let e := slice τ r J R f hr k true t
      have eq : (fun z : Fibre (τ ∘ Subtype.val : Side (testLast k r) true → _) t =>
          back (testLast k r) c z.val) = back (testLast k (R t)) (C t) ∘ e := by
        funext z
        exact congrArg Erdos366.Split.lower (hc t ⟨z.val.val,z.property⟩)
      have hli := (ho t).2.1.comp e (slice_inj τ r J R f hr hf true t)
      rw [← eq] at hli
      exact hli
    · refine ih _ _ _ (fun t => Side (testLast k (R t)) false)
        (fun t => R t ∘ Subtype.val) (fun t => front (testLast k (R t)) (C t))
        (slice τ r J R f hr k false) (slice_inj τ r J R f hr hf false)
        (fun t z => hr t ⟨z.val.val,z.property⟩) ?_ (fun t => (ho t).2.2)
      exact fun t z => congrArg Erdos366.Split.upper (hc t ⟨z.val.val,z.property⟩)

end
end Erdos366.SourceLists

