import AF21Sum

namespace Erdos366.Fibres
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Global366 Global366.Jet Erdos366.Layer
open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable {ι : Type} {r m : ℕ}

open scoped Classical

/-- Reindex both occurrences, including the orientation convention on
the diagonal. The shift is part of the slot and is transported intact. -/
theorem reindex_pairs {κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (τ : ι → Layer.Slot p E) (q : ι → ℕ)
    (σ : κ → Layer.Slot p E) (k : κ → ℕ)
    (ht : ∀ i, τ i = σ (e i)) (hq : ∀ i, q i = k (e i)) :
    pairs τ q = pairs σ k := by
  unfold pairs dots
  congr 1
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  rw [hq]
  refine congrArg (_ * ·) (Fintype.sum_equiv e _ _ (fun j => ?_))
  simp only [edge,hq,ht,EmbeddingLike.apply_eq_iff_eq]

end
end Erdos366.Fibres
