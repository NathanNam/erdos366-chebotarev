import AL21Density
import AK21Volume

namespace Erdos366.SourceLists
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.TwoBlocks Erdos366.ManyBlocks
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.GraphLift Erdos366.Cells Erdos366.Bands
open Set MeasureTheory
variable {p : Nat.Primes} {E ι β γ : Type} [Field E] {k m n : ℕ}
variable {A : Family p β} (g : β → Fontaine.Branch p E) (q : β → ℕ) (F : Data p E m)
    (color : ℝ → γ) (C : Table A q γ E m) (r : Allocation A q γ)
    [Fintype β]

def sourceMass (j : ℕ) : ℝ := ∫ x in Ioi 0, sumOrders g F j x / x

variable [Fintype γ]
theorem density_source (h : Represents g q F color C r) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    TwoBlocks.density q (fun a => testLast j (r a)) color true x = sumOrders g F j x := by
  obtain ⟨s,u,hu,he⟩ := Cells.coordinates p hx
  subst x
  let i : Cell A false γ := ⟨pattern A u,color u,Or.inl ⟨u,hu,rfl⟩⟩
  have hi : u ∈ piece color i := ⟨⟨hu,rfl⟩,rfl⟩
  exact (cell_count q color r i u hi s j).trans (read_count g q F color C r h i u hi s j).symm

theorem integrable_order (hc : ∀ y, MeasurableSet {u | color u = y})
    (h : Represents g q F color C r) (j : ℕ) :
    IntegrableOn (fun x => sumOrders g F j x / x) (Ioi 0) := by
  refine (TwoBlocks.mass_pull q (fun a => testLast j (r a)) color true hc).1.congr_fun
    (fun x hx => ?_) measurableSet_Ioi
  exact congrArg (fun y => y / x) (density_source g q F color C r h j hx)

theorem original_mass (h : Represents g q F color C r) (j : ℕ) :
    blockMass q r color j = sourceMass g F j := by
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  exact congrArg (fun y => y / x) (density_source g q F color C r h j hx)

theorem total_mass (P : Plan k m) (pos : β → Fin n) (D : Fin n → Fin m → 𝓞 E)
    (hc : ∀ y, MeasurableSet {u | color u = y}) (h : Realizes P g q pos D F color C r) :
    ∑ j ∈ Finset.range k, sourceMass g F j = Erdos366.HeadBlock.originalMass A q := by
  simp only [← original_mass g q F color C r h.2.2]
  exact directed_mass q P g r C color hc h.2.1

end
end Erdos366.SourceLists

