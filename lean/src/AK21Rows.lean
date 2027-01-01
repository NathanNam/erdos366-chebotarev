import AK21Plan
import AJ21Stage

namespace Erdos366.ManyBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.HeadBlock Erdos366.TwoBlocks
variable {p : Nat.Primes} {E ι : Type} [Field E] {k m n : ℕ} {S : Type} [CommRing S]

def testLast (k : ℕ) (r : ι → ℕ) (i : ι) := decide (r i = k)

/-- At a last block, precisely the preceding rows vanish there.
Only the rows assigned to this block need independent leading entries.
The first block requires all remaining labels to be zero. -/
def Triangular : {k m : ℕ} → Plan k m → {ι : Type} →
    (ι → Layer.Slot p E) → (ι → ℕ) → (ι → Fin m → E) → Prop
  | _, _, .one _, _, τ, r, c => (∀ i, r i = 0) ∧ Independent τ c
  | _, _, .snoc (k := h) P _, _, τ, r, c =>
    (∀ i : Side (testLast h r) false, Erdos366.Split.lower (c i.val) = 0) ∧
    Independent (τ ∘ Subtype.val) (back (testLast h r) c) ∧
    Triangular P (τ ∘ Subtype.val) (r ∘ Subtype.val) (front (testLast h r) c)

variable (τ : ι → Layer.Slot p E) (r : ι → ℕ)

theorem label_lt (P : Plan k m) (c : ι → Fin m → E)
    (h : Triangular P τ r c) : ∀ i, r i < k := by
  induction P generalizing ι with
  | one w =>
    intro i
    rw [h.1 i]
    decide
  | @snoc k m n P w ih =>
    intro i
    by_cases hi : r i = k
    · omega
    · have a : r i < k := ih _ _ _ h.2.2 ⟨i,by simp [testLast,hi]⟩
      omega

variable [Fintype ι]

theorem free_join (s : ι → Bool) (c : ι → Fin (m+n) → E) (h : Ordered τ s c) :
    Independent τ c := by
  have hi : Independent (τ ∘ pick s) (c ∘ pick s) := by
    rw [picked_index,picked_rows τ s c h]
    exact independent _ _ _ _ _ h.2.1 h.2.2
  simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using
    independent_reindex (pick s).symm _ _ hi

theorem free (P : Plan k m) (c : ι → Fin m → E)
    (h : Triangular P τ r c) : Independent τ c := by
  induction P generalizing ι with
  | one w => exact h.2
  | @snoc k m n P w ih =>
    exact free_join τ (testLast k r) c ⟨h.1,ih _ _ _ h.2.2,h.2.1⟩

end
end Erdos366.ManyBlocks

