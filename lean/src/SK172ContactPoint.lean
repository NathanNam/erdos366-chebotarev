import SK172ContactSum
import SK172ContactFrame
namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.RealLocal Global366.Jet.L63
open Erdos366.Layer Erdos366.Transport Erdos366.Cells MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 7200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

variable {x y : E} {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
    (d : Presentation x y P S L n) (i : ↥d.positiveMass) (l : L)
    (w : FinPlace E)
local notation "q" => (w.resPrime.val:ℝ)
variable {β : Type} [Fintype β] (A : Erdos366.Cells.Family w.resPrime β)
    (g : β → Gal(E/ℚ)) (h : Erdos366.Scalar.Pieces (v := w) A g)
    (hm : ∀ σ : Gal(E/ℚ), ∀ t : ℝ, 0 < t →
      (d.marked i.val l σ t ↔ ∃ j, g j = σ ∧ share d l * t ∈ A.active j))

include hm in
/-- The unnormalized cost at the dilated frequency equals the
finite-grid value in natural logarithmic units. -/
theorem leafContactPoint (u : ℝ) (hu : u ∈ Set.Ico (d.mesh.z 0) (q * d.mesh.z 0)) :
    let D := Erdos366.Cells.data A (tag (v := w) (Erdos366.SplitDigits.incl w) g)
      (fun _ => 1) (Erdos366.Scalar.ones E β) (Erdos366.Scalar.free_ones A _ g h)
    cost D (LinearEquiv.refl _ _) 0 (share d l * u) =
      Real.log q * fullFn d.mesh.M (p := w.resPrime) (K := E) ⟨w,rfl⟩
        (SlotEnergy.indicator d.marked i.val l) u := by
  intro D
  let := (aligned_finite D (share d l * u)).fintype
  obtain ⟨e,hin,he,hs⟩ := leafIndices d i l w A g h hm u hu
  rw [Erdos366.Embedding.point_contact D (fun _ _ => by simp [D,data,Erdos366.Scalar.ones])]
  unfold Erdos366.Embedding.contactSum
  refine Eq.trans (Erdos366.Embedding.unordered_eq (slots D (share d l*u)) (orders D (share d l*u))
    (fun j => (Fintype.equivFin (aligned D (share d l * u)) j).val)
    (Fin.val_injective.comp (Fintype.equivFin _).injective)) ?_
  let Q := fun (k : Fin d.mesh.M) σ => d.marked i.val l σ (q^k.val*u)
  refine Eq.trans (contactGrid (p := w.resPrime) (E := E) ⟨w,rfl⟩ Q (slots D (share d l*u)) e
    hin ?_ hs) ?_
  · intro z
    refine Prod.ext (he z).1.symm ?_
    change Erdos366.Action.branchOf (v := w) (Erdos366.SplitDigits.incl w) (g z.val.2) =
      atBranch (p := w.resPrime) (K := E) ⟨w,rfl⟩ (e z).2
    exact congrArg (atBranch (p := w.resPrime) (K := E) ⟨w,rfl⟩) (he z).2.symm

  · unfold fullFn
    refine congrArg (fun a => Real.log q * fullTotal (p := w.resPrime) (K := E) (M := d.mesh.M) ⟨w,rfl⟩ a) ?_
    funext k σ
    by_cases hσ : d.marked i.val l σ (q^k.val*u) <;>
      simp [Q,SlotEnergy.indicator,hσ]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.leafContactPoint
