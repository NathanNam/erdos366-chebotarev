import SK158Layer
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

/-- Restrict a linear relation to a single priority block and put zeros
elsewhere. The resulting rows are a subset of the monomial basis. -/
theorem stageRow_free (g : Gal(E/ℚ)) {u : ℝ} (hu : 0 < u) {k : ℕ}
    (hk : 0 < k) (h : Option S) :
    LinearIndependent E
      (fun i : {i : Live d g u k // block i.val = h} =>
        fun j : {j // block (b.yOrd.symm j) = h} =>
          stageRow d b g u k i.val j.val) := by
  let J := {i : Live d g u k // block i.val = h}
  let idx : J → Coord n S := fun i => i.val.val
  have hf : Function.Injective idx := fun _ _ e => Subtype.ext (Subtype.ext e)
  have hi := (Component.mono_independent S n d.form.unimodular g).comp idx hf
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  apply Fintype.linearIndependent_iff.mp hi a
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Function.comp_apply]
  by_cases hj : block j = h
  · let l : {l // block (b.yOrd.symm l) = h} := ⟨b.yOrd j,by simpa using hj⟩
    have he := congrFun ha l
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, stageRow,
      l, Equiv.symm_apply_apply] at he
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
    have hv := congrFun ((Component.lead_of_form d.form g hu hk).head i.val) j
    rw [Component.piece_apply, ite_eq_left (congrArg d.form.priority (hj.trans i.property.symm))] at hv
    exact congrArg (a i • ·) hv.symm
  · apply Finset.sum_eq_zero
    intro i _
    have hh : block (idx i) ≠ block j := fun h' => hj (h'.symm.trans i.property)
    change a i • Component.monomials S n x y d.form.c d.form.d g (idx i) j = 0
    rw [Component.mono_other g _ _ hh,smul_zero]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.stageRow_free
