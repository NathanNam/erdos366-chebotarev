import AK21Step

namespace Erdos366.ManyBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.HeadBlock Erdos366.TwoBlocks
variable {p : Nat.Primes} {E ι : Type} [Field E] {k m n : ℕ} {S : Type} [CommRing S]
variable [NumberField E] [IsGalois ℚ E] (P : Plan k m) (φ : S →+* (prism p).R E)
  (X : Bases S P) (τ : ι → Layer.Slot p E) (q r : ι → ℕ) (c : ι → Fin m → E) [Fintype ι]

theorem separation (h : Triangular P τ r c) :
    ∃ M, Margin P φ X τ q r c M := by
  induction P generalizing ι with
  | one w => exact ⟨_,initial φ τ q r c w X h⟩
  | @snoc k m n P w ih =>
    obtain ⟨M,hm⟩ := ih X.1 (τ ∘ Subtype.val) (q ∘ Subtype.val) (r ∘ Subtype.val)
      (front (testLast k r) c) h.2.2
    exact append_margin P w φ X.1 X.2 τ q r c h M hm

/-- One bound works for every offset vector, and every frequency at least one. -/
theorem point_many (h : Triangular P τ r c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, Gaps k M t → ∀ u : ℝ, 1 ≤ u →
      signedCost τ q (frame P φ X) c (fun j => u * shifted P t j) =
        ∑ j ∈ Finset.range k, (pieceCost P φ X τ q r c j u + u * t j * amount q r j) := by
  obtain ⟨M,_,hM,hm⟩ := separation P φ X τ q r c h
  exact ⟨M,hM,fun t ht => (hm t ht).2⟩

end
end Erdos366.ManyBlocks

