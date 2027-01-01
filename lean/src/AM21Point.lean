import AM21Index
import AM21Reindex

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

/-- Read the leading restrictions using only the original list data.
The fallback is unused on the base interval of every realization. -/
def lead (Y : Data p E m) (j : ℕ) (u : ℝ) : ℝ :=
  if _h : Finite (Occ Y u) then
    let := Fintype.ofFinite (Occ Y u)
    pieceCost P φ X (placeAt Y u) (orderAt Y u) (blockAt Y u) (rowAt Y u) j u
  else 0

def leadingVolume (Y : Data p E m) (j : ℕ) : ℝ :=
  ∫ u in Cells.base p, lead P φ X Y j u / u^2

variable [Fintype β]
theorem point (ht : Directed q P G r C) (h : Represents G q Y color C r)
    (hu : u ∈ piece color i) (j : ℕ) :
    lead P φ X Y j u =
      pieceCost P φ X (location G q i) (countAt q i) (r i) (C i) j u := by
  have hf := occ_finite G q Y u color C r h hu.1.1
  obtain ⟨e,hτ,hq,hr,hc⟩ := indexed G q Y u color C r i h hu
  rw [lead,dite_eq_left hf]
  let := Fintype.ofFinite (Occ Y u)
  rw [hτ,hq,hr,hc]
  exact piece_reindex P φ X _ _ _ _ e (ht i) j u

end
end Erdos366.Leading

