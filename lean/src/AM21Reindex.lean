import AL21End
import T18Real

namespace Erdos366.Leading
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.TwoBlocks Erdos366.ManyBlocks
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.GraphLift Erdos366.Cells Erdos366.Bands
open Erdos366.SourceLists Erdos366.HeadBlock Erdos366.Split
open Set MeasureTheory
variable {p : Nat.Primes} {E ι β γ : Type} [Field E] {k m n : ℕ}
variable {κ S : Type} [CommRing S]
    (P : Plan k m) (φ : S →+* (prism p).R E) (X : Bases S P)
    (τ : ι → Layer.Slot p E) (q r : ι → ℕ) (c : ι → Fin m → E)

def cut (e : κ ≃ ι) (k : ℕ) (b : Bool) :
    Side (testLast k (r ∘ e)) b ≃ Side (testLast k r) b :=
  e.subtypeEquiv (fun _ => Iff.rfl)

variable [NumberField E] [IsGalois ℚ E] [Fintype ι] [Fintype κ]

theorem piece_reindex (e : κ ≃ ι) (h : Triangular P τ r c) (j : ℕ) (u : ℝ) :
    pieceCost P φ X (τ ∘ e) (q ∘ e) (r ∘ e) (c ∘ e) j u =
    pieceCost P φ X τ q r c j u := by
  induction P generalizing ι κ with
  | one w =>
    exact Transport.signed_reindex e τ q (outside φ X.val X.property) c h.2 _
  | @snoc k m n P w ih =>
    rw [pieceCost,pieceCost]
    by_cases hj : j = k
    · rw [ite_eq_left hj,ite_eq_left hj]
      exact Transport.signed_reindex (cut r e k true)
        (τ ∘ Subtype.val) (q ∘ Subtype.val)
        (outside φ X.2.val X.2.property) (back (testLast k r) c) h.2.1 (fun a => u*w a)
    · rw [ite_eq_right hj,ite_eq_right hj]
      exact ih X.1 (τ ∘ Subtype.val) (q ∘ Subtype.val) (r ∘ Subtype.val)
        (front (testLast k r) c) (cut r e k false) h.2.2

end
end Erdos366.Leading

