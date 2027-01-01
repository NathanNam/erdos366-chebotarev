import AK21Cells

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

variable [Fintype γ] (color : ℝ → γ)

def blockVolume (j : ℕ) :=
  ∑ i : Cell A false γ, ∫ u in piece color i,
    pieceCost P φ X (location g q i) (countAt q i) (r i) (V i) j u / u^2

theorem volume_many (hc : ∀ y, MeasurableSet {u | color u = y})
    (h : Directed q P g r V) (t : ℕ → ℝ) (hg : Fits q P φ X g r V t) :
    outerVolume g q V (frame P φ X) (shifted P t) color =
      ∑ j ∈ Finset.range k, (t j * blockMass q r color j + blockVolume q P φ X g r V color j) := by
  unfold outerVolume
  simp only [cell_many q P φ X g r V _ color hc h t hg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mass_pull_many q r color hc,Finset.mul_sum,Finset.sum_add_distrib]
  rfl

omit [NumberField E] [IsGalois ℚ E] in
theorem directed_mass (hc : ∀ y, MeasurableSet {u | color u = y})
    (h : Directed q P g r V) :
    ∑ j ∈ Finset.range k, blockMass q r color j = originalMass A q :=
  mass_sum q r color hc (fun i => label_lt _ _ _ _ (h i))

end
end Erdos366.ManyBlocks

