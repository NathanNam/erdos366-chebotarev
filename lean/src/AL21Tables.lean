import AL21Transport
import AL21Levels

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
variable {A : Family p β} (P : Plan k m) (g : β → Fontaine.Branch p E) (q : β → ℕ)
  (pos : β → Fin n) (D : Fin n → Fin m → 𝓞 E) (F : Data p E m)

variable (i : Cell A false γ) (C : Table A q γ E m)
    (r : Allocation A q γ) (t : Layer.Slot p E)

/-- One bijection must work for all three data. The target index is
the position of an entry in the independently ordered source list. -/
def Matches (B : Batch E m) : Prop :=
  ∃ e : Fibre (location g q i) t ≃ Idx B,
    (∀ z, orders B (e z) = countAt q i z.val) ∧
    (∀ z, C i z.val = coeffs B (e z)) ∧
    (∀ z, r i z.val = labels B (e z))

theorem table_order (B : Cell A false γ → Layer.Slot p E → Batch E m)
    (h : ∀ a y, Within P (labels (B a y)) (coeffs (B a y)))
    (he : ∀ a y, Matches g q a C r y (B a y)) :
    Directed q P g r C := by
  intro a
  choose e _ hc hr using he a
  exact join_slots P _ _ _ (fun y => Idx (B a y)) (fun y => labels (B a y))
    (fun y => coeffs (B a y)) (fun y => e y) (fun y => (e y).injective) hr hc (h a)

variable [Fintype β]

theorem attach (B : Cell A false γ → Layer.Slot p E → Batch E m)
    (ho : ∀ a : Cell A false γ, Independent (location g q a) (outer q pos D a))
    (hn : ∀ a y, LinearIndependent E (coeffs (B a y)))
    (hp : ∀ a y j, 0 < orders (B a y) j)
    (he : ∀ a y l, 0 < l →
      level E (localQ (location g q a) y (countAt q a)) l
        (rowsAt (location g q a) y (outer q pos D a)) =
      level E (orders (B a y)) l (coeffs (B a y))) :
    ∃ (V : Table A q γ E m) (R : Allocation A q γ),
      Valid g q pos D V ∧ ∀ a y, Matches g q a V R y (B a y) := by
  obtain ⟨V,hv,hj⟩ := reindex_table g q pos D (fun a y => Idx (B a y))
    (fun a y => orders (B a y)) (fun a y => coeffs (B a y)) ho hn hp he
  choose e hu hc using hj
  let R : Allocation A q γ :=
    fun a z => labels (B a (location g q a z)) (e a (location g q a z) ⟨z,rfl⟩)
  refine ⟨V,R,hv,fun a y => ⟨e a y,hu a y,fun z => congrFun (hc a y) z,?_⟩⟩
  rintro ⟨z,rfl⟩
  rfl

end
end Erdos366.SourceLists

