import AL21Empty
import AL21Tables
import AL21Colors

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
variable {A : Family p β} (P : Plan k m) (g : β → Fontaine.Branch p E) (q : β → ℕ)
  (pos : β → Fin n) (D : Fin n → Fin m → 𝓞 E) (F : Data p E m)
  (color : ℝ → γ) (C : Table A q γ E m) (r : Allocation A q γ)

/-- On each actual piece, match every slot to the original list at its
unaligned frequency. This covers the slots whose list is empty as well. -/
def Represents : Prop :=
  ∀ i u, u ∈ piece color i → ∀ t, Matches g q i C r t (readList F u t)

def Realizes : Prop :=
  Valid g q pos D C ∧ Directed q P g r C ∧ Represents g q F color C r

variable [Fintype β]
theorem realize (h : Conditions P g q pos D F A)
    (u : Cell A false γ → ℝ)
    (hu : ∀ i, u i ∈ Cells.base p ∧ pattern A (u i) = i.val)
    (hs : ∀ i x, x ∈ piece color i → ∀ z : i.val,
      F (g z.val.2) ((p.val:ℝ)^z.val.1 * x) = F (g z.val.2) ((p.val:ℝ)^z.val.1 * u i)) :
    ∃ (V : Table A q γ E m) (R : Allocation A q γ), Realizes P g q pos D F color V R := by
  let B := fun i => readList F (u i)
  have a (i) (t) := at_sample P g q pos D F i (u i) t (hu i).1 (hu i).2 h
  have b (i) (t : Layer.Slot p E) := h t.2 ((p.val:ℝ)^t.1 * u i)
    (mul_pos (zpow_pos (by exact_mod_cast p.property.pos) _) (zero_lt_one.trans_le (hu i).1.1))
  obtain ⟨V,R,hv,he⟩ := attach g q pos D B (fun i j => (a i (location g q i j)).1)
    (fun i t => (b i t).2.1) (fun i t => (b i t).2.2.1) (fun i t => (a i t).2)
  refine ⟨V,R,hv,table_order P g q V R B (fun i t => (b i t).2.2.2.2) he,?_⟩
  intro i x hx t
  rw [same_list P g q pos D F h i t (u i) x (hu i).1 (hu i).2 hx.1.1 hx.1.2 (hs i x hx)]
  exact he i t

theorem realize_all {δ : Type} [Finite δ] (G : δ → β → Fontaine.Branch p E)
    (L : δ → Data p E m) (hs : ∀ e, StepData (G e) (L e))
    (h : ∀ e, Conditions P (G e) q pos D (L e) A) :
    ∃ (γ : Type) (_ : Fintype γ) (c : ℝ → γ)
      (V : δ → Table A q γ E m) (R : δ → Allocation A q γ),
      (∀ y, MeasurableSet {x | c x = y}) ∧
      ∀ e, Realizes P (G e) q pos D (L e) c (V e) (R e) := by
  obtain ⟨γ,fin,c,u,hc,hu,hx⟩ := simultaneous A G L hs
  choose V R hR using fun e => realize P (G e) q pos D (L e) c (h e) u hu (hx e)
  exact ⟨γ,fin,c,V,R,hc,hR⟩

end
end Erdos366.SourceLists

