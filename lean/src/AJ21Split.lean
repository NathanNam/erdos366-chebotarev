import AJ21Stage

namespace Erdos366.TwoBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.HeadBlock
variable {p : Nat.Primes} {E ι : Type} [Field E] {m n : ℕ}
  (τ : ι → Layer.Slot p E) (q : ι → ℕ)
  (r : ι → Bool) (c : ι → Fin (m+n) → E)
  [Fintype ι] [NumberField E] [IsGalois ℚ E] (F : Coordinates p E m) (G : Coordinates p E n)
  (w : Fin m → ℝ) (v : Fin n → ℝ)

def firstValue (u : ℝ) :=
  signedCost (τ ∘ Subtype.val) (q ∘ Subtype.val) F (front r c) (fun i => u*w i)

def lastValue (u : ℝ) :=
  signedCost (τ ∘ Subtype.val) (q ∘ Subtype.val) G (back r c) (fun i => u*v i)

def sideOrder (b : Bool) : ℝ := ∑ i : Side r b, (q i.val:ℝ)

theorem split_cost (h : Ordered τ r c) (hc : Independent τ c)
    (a b u : ℝ) (hu : 1 ≤ u) (hg : limit τ q r c F G w v h ≤ a-b) :
    signedCost τ q (diagonal F G) c (fun j => u * depths w v a b j) =
      firstValue τ q r c F w u + u*a*sideOrder q r false +
      (lastValue τ q r c G v u + u*b*sideOrder q r true) := by
  apply (combine τ q r c F G h hc (depths w v a b) u).trans
  refine (split_at (earlierBlock τ q r c F h) (laterBlock τ q r c G h) (prior r c)
    (fun i => a+w i) (fun j => b+v j) u (gap_at τ q r c F G w v h a b u hu hg)).trans ?_
  exact congrArg₂ (· + ·) (Split.translate (earlierBlock τ q r c F h) w u a)
    (Split.translate (laterBlock τ q r c G h) v u b)

end
end Erdos366.TwoBlocks
