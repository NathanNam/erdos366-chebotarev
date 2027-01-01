import AM21Point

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
variable {S : Type} [CommRing S] [NumberField E] [IsGalois ℚ E]
    (P : Plan k m) (φ : S →+* (prism p).R E) (X : Bases S P)
variable {A : Family p β} (G : β → Fontaine.Branch p E) (q : β → ℕ)
    (Y : Data p E m) (u : ℝ) (color : ℝ → γ) (C : Table A q γ E m) (r : Allocation A q γ)
    (i : Cell A false γ)

variable [Fintype β] [Fintype γ]
theorem volume (hc : ∀ y, MeasurableSet {u | color u = y})
    (ht : Directed q P G r C) (h : Represents G q Y color C r) (j : ℕ) :
    IntegrableOn (fun u => lead P φ X Y j u / u^2) (Cells.base p) ∧
    leadingVolume P φ X Y j = blockVolume q P φ X G r C color j := by
  refine Cells.integrate A false color hc _
    (fun a w => pieceCost P φ X (location G q a) (countAt q a) (r a) (C a) j w / w^2)
    (fun a => band_integrable (band_piece hc a) _
      (piece_cont P φ X _ _ _ _ (ht a) j)) ?_
  intro a x hx
  exact congrArg (fun z : ℝ => z / x^2) (point P φ X G q Y x color C r a ht h hx j)

end
end Erdos366.Leading
