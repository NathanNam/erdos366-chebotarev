import SK172ContactIntegral
import SK172ContactPoint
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
    (d : Presentation x y P S L n) (p : Nat.Primes) (v : PPlace E p.val)
    (i : ↥d.positiveMass) (l : L)
    {β : Type} [Fintype β] (A : Erdos366.Cells.Family v.val.resPrime β)
    (g : β → Gal(E/ℚ)) (h : Erdos366.Scalar.Pieces (v := v.val) A g)

/-- The scalar contact in 6.20 on a leaf with reported frequencies
scaled by its share is exactly the mesh contact divided by that share. -/
theorem leafContacts
    (hm : ∀ σ : Gal(E/ℚ), ∀ t : ℝ, 0 < t →
      (d.marked i.val l σ t ↔ ∃ j, g j = σ ∧ share d l * t ∈ A.active j)) :
    Erdos366.Scalar.contacts (v := v.val) A (Erdos366.SplitDigits.incl v.val)
      g (fun _ => 1) h =
    fullContactAt (d.mesh.z 0) d.mesh.M v (SlotEnergy.indicator d.marked i.val l) / share d l := by
  obtain ⟨w,hw⟩ := v
  have hp : p = w.resPrime := Subtype.ext hw.symm
  subst p
  let D := Erdos366.Cells.data A (tag (v := w) (Erdos366.SplitDigits.incl w) g)
    (fun _ => 1) (Erdos366.Scalar.ones E β) (Erdos366.Scalar.free_ones A _ g h)
  have hc : 0 < share d l := by unfold share; positivity
  rw [← Erdos366.Scalar.pair_cost]
  refine contactIntegral w.resPrime (cost D (LinearEquiv.refl _ _) 0)
    (fullFn d.mesh.M (p := w.resPrime) (K := E) ⟨w,rfl⟩ (SlotEnergy.indicator d.marked i.val l))
    (d.mesh.z 0) (share d l) d.mesh.positive hc ?_ (leafContactPoint d i l w A g h hm)
  have hh := Erdos366.Transport.base_band D (LinearEquiv.refl _ _) 0 (Erdos366.Scalar.trivial_flag w.resPrime E)
    1 (share d l * d.mesh.z 0) one_pos (mul_pos hc d.mesh.positive)
  rw [mul_one] at hh
  exact hh

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.leafContacts
