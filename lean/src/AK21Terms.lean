import AK21Orders

namespace Erdos366.ManyBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.HeadBlock Erdos366.TwoBlocks
variable {p : Nat.Primes} {E ι : Type} [Field E] {k m n : ℕ} {S : Type} [CommRing S]

variable [NumberField E] [IsGalois ℚ E]

/-- Leading volume of block j on an aligned cell. Each descent keeps the
slot and order of the same occurrence. Only indices j < k are used. -/
def pieceCost : {k m : ℕ} → (P : Plan k m) → (S →+* (prism p).R E) → Bases S P →
    {ι : Type} → [Fintype ι] → (ι → Layer.Slot p E) → (ι → ℕ) → (ι → ℕ) →
    (ι → Fin m → E) → ℕ → ℝ → ℝ
  | _, _, .one w, φ, X, _, _, τ, q, _, c, _, u =>
    signedCost τ q (outside φ X.val X.property) c (fun j => u * w j)
  | _, _, .snoc (k := h) P w, φ, X, _, _, τ, q, r, c, j, u =>
    if j = h then lastValue τ q (testLast h r) c (outside φ X.2.val X.2.property) w u
    else pieceCost P φ X.1 (τ ∘ Subtype.val) (q ∘ Subtype.val) (r ∘ Subtype.val)
      (front (testLast h r) c) j u

variable (P : Plan k m) (φ : S →+* (prism p).R E)
  (X : Bases S P) (τ : ι → Layer.Slot p E) (q r : ι → ℕ) (c : ι → Fin m → E) [Fintype ι]

def sumCost (t : ℕ → ℝ) (u : ℝ) :=
  ∑ j ∈ Finset.range k, (pieceCost P φ X τ q r c j u + u * t j * amount q r j)

theorem piece_cont (h : Triangular P τ r c) (j : ℕ) :
    Continuous (pieceCost P φ X τ q r c j) := by
  induction P generalizing ι with
  | one w =>
    exact (signed_laws τ q (outside φ X.val X.property) c h.2).2.2.2.1.comp
      (show Continuous (fun u : ℝ => (fun j => u*w j)) from by fun_prop)
  | @snoc k m n P w ih =>
    by_cases hj : j = k
    · simp only [show pieceCost (P.snoc w) φ X τ q r c j =
        lastValue τ q (testLast k r) c (outside φ X.2.val X.2.property) w from
        funext fun _ => ite_eq_left hj]
      exact (signed_laws _ _ _ _ h.2.1).2.2.2.1.comp
        (show Continuous (fun u : ℝ => (fun j => u*w j)) from by fun_prop)
    · have eq : pieceCost (P.snoc w) φ X τ q r c j =
          pieceCost P φ X.1 (τ ∘ Subtype.val) (q ∘ Subtype.val) (r ∘ Subtype.val)
            (front (testLast k r) c) j := funext fun _ => ite_eq_right hj
      rw [eq]
      apply ih
      exact h.2.2

end
end Erdos366.ManyBlocks

