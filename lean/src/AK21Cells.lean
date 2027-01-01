import AK21Separation
import AK21Mass
import AJ21Integral
import AI21Volume

namespace Erdos366.ManyBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.HeadBlock Erdos366.TwoBlocks
variable {p : Nat.Primes} {E ι : Type} [Field E] {k m n : ℕ} {S : Type} [CommRing S]
open Erdos366.GraphLift Erdos366.Cells Erdos366.Bands
open Set MeasureTheory OAI.NumberTheory.Beal.Profile Erdos366.Sep
variable {β γ : Type} {A : Family p β} (q : β → ℕ)
variable (P : Plan k m) (φ : S →+* (prism p).R E)
  (X : Bases S P) (g : β → Fontaine.Branch p E) (r : Allocation A q γ) (V : Table A q γ E m)
  [Fintype β] [NumberField E] [IsGalois ℚ E] (i : Cell A false γ)
local notation "τ₀" => location g q i
local notation "q₀" => countAt q i

def Directed : Prop := ∀ j, Triangular P (location g q j) (r j) (V j)

def Fits (t : ℕ → ℝ) : Prop :=
  ∀ j, Triangular P (location g q j) (r j) (V j) → ∀ u : ℝ, 1 ≤ u →
    leading g q j V (frame P φ X) (shifted P t) u =
    sumCost P φ X (location g q j) (countAt q j) (r j) (V j) t u

theorem cell_many (color : ℝ → γ) (hc : ∀ y, MeasurableSet {u | color u = y})
    (h : Directed q P g r V) (t : ℕ → ℝ) (hg : Fits q P φ X g r V t) :
    (∫ u in piece color i, leading g q i V (frame P φ X) (shifted P t) u / u^2) =
      ∑ j ∈ Finset.range k, (t j * (amount q₀ (r i) j * ∫ u in piece color i, (1:ℝ) / u)
        + ∫ u in piece color i, pieceCost P φ X τ₀ q₀ (r i) (V i) j u / u^2) := by
  have hs := band_piece hc i
  let f (j : ℕ) (u : ℝ) :=
    (pieceCost P φ X τ₀ q₀ (r i) (V i) j u + u*t j*amount q₀ (r i) j) / u^2
  have step (j : ℕ) := integrate_shift hs
    (piece_cont P φ X τ₀ q₀ (r i) (V i) (h i) j) (t j) (amount q₀ (r i) j)
  have hi (j) (_ : j ∈ Finset.range k) : IntegrableOn (f j) (piece color i) := (step j).1
  calc
    _ = ∫ u in piece color i, ∑ j ∈ Finset.range k, f j u := by
      refine setIntegral_congr_fun hs.measurable fun u hu => ?_
      rw [hg i (h i) u hu.1.1.1,sumCost,Finset.sum_div]
    _ = _ := by
      rw [integral_finsetSum _ hi]
      exact Finset.sum_congr rfl fun j _ => (step j).2

end
end Erdos366.ManyBlocks

