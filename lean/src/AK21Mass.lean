import AK21Orders
import AJ21Mass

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

abbrev Allocation (A : Family p β) (q : β → ℕ) (γ : Type) :=
  ∀ i : Cell A false γ, Live q i → ℕ

variable (r : Allocation A q γ) (color : ℝ → γ) [Fintype β] [Fintype γ]

/-- For block j we use the original bands of exactly its assigned
occurrences. In particular, several rows at a slot count separately. -/
def blockMass (j : ℕ) :=
  assignedMass q (fun i => testLast j (r i)) color true

theorem mass_pull_many (hc : ∀ y, MeasurableSet {u | color u = y}) (j : ℕ) :
    blockMass q r color j =
    ∑ i : Cell A false γ, amount (countAt q i) (r i) j * ∫ u in piece color i, (1:ℝ) / u := by
  unfold blockMass
  rw [(mass_pull q _ _ _ hc).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [amount_last]
  rfl

theorem mass_sum (hc : ∀ y, MeasurableSet {u | color u = y})
    (h : ∀ i z, r i z < k) :
    ∑ j ∈ Finset.range k, blockMass q r color j = originalMass A q := by
  simp only [mass_pull_many q r color hc]
  rw [Finset.sum_comm,active_mass q color hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul,amount_sum _ _ (h i)]

end
end Erdos366.ManyBlocks

