import SK182ListLevels
import SK158Head

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory Erdos366 Erdos366.SourceLists
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (b : Stage d) (g : Gal(E/ℚ)) (u : ℝ)

theorem listZero182 (hu : 0 < u) (i : SourceLists.Idx (batch182 d b g u))
    (j : Fin (Fintype.card (Coord n S)))
    (h : labels (batch182 d b g u) i < blockOrder182 d b j) :
    coeffs (batch182 d b g u) i j = 0 := by
  rw [listLabel182] at h
  rw [listRow182]
  exact d.form.later g u hu _ (liveEquiv182 d b g u i).property _ ((rankLt182 d _ _).mp h)

/-- Independence in a head block after enumerating the rows and compressing
priorities. The argument also covers labels beyond the last block. -/
theorem listHead182 (hu : 0 < u) (h : ℕ) :
    LinearIndependent E
      (fun i : {i // labels (batch182 d b g u) i = h} =>
        fun j : {j // blockOrder182 d b j = h} =>
          coeffs (batch182 d b g u) i.val j.val) := by
  let J := {i // labels (batch182 d b g u) i = h}
  let idx : J → Coord n S := fun i => (liveEquiv182 d b g u i.val).val
  have hf : Function.Injective idx :=
    fun _ _ e => Subtype.ext ((liveEquiv182 d b g u).injective (Subtype.ext e))
  have hv (i : J) : (rank182 d (SlotEnergy.block (idx i))).val = h :=
    (listLabel182 d b g u i.val).symm.trans i.property
  have hi := (Component.mono_independent S n d.form.unimodular g).comp idx hf
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  apply Fintype.linearIndependent_iff.mp hi a
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Function.comp_apply]
  by_cases hj : (rank182 d (SlotEnergy.block j)).val = h
  · let l : {l // blockOrder182 d b l = h} := ⟨b.yOrd j,by simpa [blockOrder182] using hj⟩
    have he := congrFun ha l
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, listRow182,
      stageRow, l, Equiv.symm_apply_apply] at he
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) he
    have hi' : SlotEnergy.block j = SlotEnergy.block (idx i) :=
      (rank182 d).injective (Fin.ext (hj.trans (hv i).symm))
    have hw := congrFun ((Component.lead_of_form d.form g hu one_pos).head
      (liveEquiv182 d b g u i.val)) j
    rw [Component.piece_apply, ite_eq_left (congrArg d.form.priority hi')] at hw
    exact congrArg (a i • ·) hw.symm
  · apply Finset.sum_eq_zero
    intro i _
    have hh : SlotEnergy.block (idx i) ≠ SlotEnergy.block j := by
      intro he
      exact hj (he ▸ hv i)
    change a i • Component.monomials S n x y d.form.c d.form.d g (idx i) j = 0
    rw [Component.mono_other g _ _ hh,smul_zero]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.listZero182
#print axioms Erdos366.Skeleton.Neutral.listHead182
