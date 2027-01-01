import AJ21Rows
import AI21Mass
import AH21Scale

namespace Erdos366.TwoBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.HeadBlock Erdos366.GraphLift Erdos366.Cells Erdos366.Bands
open Set MeasureTheory OAI.NumberTheory.Beal.Profile Erdos366.Sep
variable {p : Nat.Primes} {β γ : Type} {A : Family p β}
  (q : β → ℕ)

abbrev Assignment (A : Family p β) (q : β → ℕ) (γ : Type) :=
  ∀ i : Cell A false γ, Live q i → Bool

variable (r : Assignment A q γ) (color : ℝ → γ) (b : Bool)

abbrev Occurrence := Σ i : Cell A false γ, Side (r i) b

def raw (z : Occurrence q r b) : Set ℝ :=
  sourceBand p (piece color z.1) z.2.val.val.val.1

def multiplicity (z : Occurrence q r b) : ℝ := countAt q z.1 z.2.val

variable [Fintype β] [Fintype γ]

def density (x : ℝ) :=
  ∑ z : Occurrence q r b, (raw q r color b z).indicator (fun _ => multiplicity q r b z) x

def assignedMass := ∫ x in Ioi 0, density q r color b x / x

omit [Fintype γ] in
def subtotal (i : Cell A false γ) : ℝ :=
  ∑ j : Side (r i) b, (countAt q i j.val : ℝ)

theorem mass_pull (hc : ∀ y, MeasurableSet {u | color u = y}) :
    IntegrableOn (fun x => density q r color b x / x) (Ioi 0) ∧
    assignedMass q r color b =
      ∑ i : Cell A false γ, subtotal q r b i * ∫ u in piece color i, (1:ℝ) / u := by
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  have hb (z : Occurrence q r b) : IsBand (raw q r color b z) :=
    band_image (band_piece hc z.1) (zpow_pos hp z.2.val.val.val.1)
  obtain ⟨hi,he⟩ := linear_sum (raw q r color b) hb (multiplicity q r b)
  refine ⟨hi,he.trans ?_⟩
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [subtotal,Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact congrArg (fun a : ℝ => (countAt q i z.val:ℝ)*a)
    (linear_dilate (band_piece hc i) (zpow_pos hp z.val.val.val.1))

end
end Erdos366.TwoBlocks
