import CrossCover

/-! The two errors that cannot be improved by rearranging leaves at
fixed packet and scalar profiles. The leaf contribution to the third
error is isolated without assigning a sign to any energy. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep Ortho Finset
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
variable {n J : ℕ}
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Net
variable [IsGalois ℚ K] {P S L L' : Type} [Fintype P] [Fintype S] [Fintype L] [Fintype L']
   (D : Inputs x y P S L n) (E : Inputs x y P S L' n)

theorem unchanged (hm : D.mesh = E.mesh) (hq : counts D.marked = counts E.marked)
    (hf : D.scalar = E.scalar) (e d t : ℝ) :
    residue D.build.data e d = residue E.build.data e d ∧
    archError D.build.data t = archError E.build.data t := by
  constructor
  · simp only [residue,energy,Presentation.data,Inputs.build,hm,hf]
  · change (∑ i, D.mesh.A (counts D.marked i)) - (∑ j, D.mesh.A (D.scalar j)) - t =
      (∑ i, E.mesh.A (counts E.marked i)) - (∑ j, E.mesh.A (E.scalar j)) - t
    rw [hm,hq,hf]

theorem leaf_difference (hm : D.mesh = E.mesh) (hq : counts D.marked = counts E.marked)
    (e d : ℝ) :
    dispersion D.build.data e d - dispersion E.build.data e d =
      ∑ i, (leafCost D.build.data e d i - leafCost E.build.data e d i) := by
  unfold dispersion
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hx : energy D.build.data e d (packet D.build.data i) =
      energy E.build.data e d (packet E.build.data i) := by
    change energy D.build.data e d (counts D.marked i) =
      energy E.build.data e d (counts E.marked i)
    simp only [energy,Presentation.data,Inputs.build,hm,hq]
  rw [hx,sub_sub_sub_cancel_right]

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms unchanged
#print axioms leaf_difference
