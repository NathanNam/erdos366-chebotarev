import AL21Data
import AL21Sample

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

variable {δ : Type} [Finite δ] [Fintype β] (A : Family p β)
  (g : δ → β → Fontaine.Branch p E) (F : δ → Data p E m)

/-- One finite color type for every shift that can occur, every original
branch in the profile, and all the initial embeddings. -/
theorem simultaneous (h : ∀ e, StepData (g e) (F e)) :
    ∃ (γ : Type) (_ : Fintype γ) (color : ℝ → γ) (u : Cell A false γ → ℝ),
      (∀ y, MeasurableSet {x | color x = y}) ∧
      (∀ i, u i ∈ Cells.base p ∧ pattern A (u i) = i.val) ∧
      (∀ e i x, x ∈ piece color i → ∀ z : i.val,
        F e (g e z.val.2) ((p.val:ℝ)^z.val.1 * x) =
        F e (g e z.val.2) ((p.val:ℝ)^z.val.1 * u i)) := by
  obtain ⟨T,_,ht⟩ := finite_window A
  let B : Set (Batch E m) := ⋃ a : δ × β, range (F a.1 (g a.1 a.2))
  have hb : B.Finite := finite_iUnion fun a => (h a.1 a.2).1
  let := hb.fintype
  let I := ↥T × δ × β
  let : Fintype δ := Fintype.ofFinite δ
  let s (a : I) : ℤ := a.1.val
  let d (a : I) (x : ℝ) : ↥B :=
    ⟨F a.2.1 (g a.2.1 a.2.2) x, mem_iUnion.mpr ⟨a.2,x,rfl⟩⟩
  have hd (a : I) (y : ↥B) : MeasurableSet {x | d a x = y} := by
    simp only [d,Subtype.ext_iff]
    exact (h a.2.1 a.2.2).2 y.val
  obtain ⟨c,u,hc,hu⟩ := refine_steps A s d hd
  refine ⟨I → ↥B,inferInstance,c,u,hc,fun i => ⟨(hu i).1,(hu i).2.1⟩,?_⟩
  intro e i x hx z
  have hs : z.val.1 ∈ T := ht x hx.1.1 z.val (hx.1.2.symm ▸ z.property)
  exact congrArg Subtype.val ((hu i).2.2.2 x hx (⟨z.val.1,hs⟩,e,z.val.2))

end
end Erdos366.SourceLists

