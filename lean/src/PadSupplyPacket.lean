import PadSupplyUniform

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {K : Type} [Field K] [NumberField K] {M : ℕ}
namespace Station

variable {P S : Type} [Fintype P] [Fintype S] {T : Slots K M} {r n : ℕ} [IsGalois ℚ K]
  {x y : K}
namespace Sheet
variable (E : Sheet T P r)

theorem actual (D : Inputs x y P S (Leaves r (tailDepth r)) n) (X : ℝ)
    (hd : D.depth = depth r (tailDepth r)) (hm : D.marked = E.matrix X) :
    dispersion D.build.data (Module.finrank ℚ K) (fieldDisc K) =
      ∑ i, E.charge D.mesh X i := by
  unfold dispersion
  apply sum_congr rfl
  intro i _
  change (∑ l, D.mesh.value (indicator D.marked i l) / ((2:ℝ)^D.depth l)⁻¹) -
    D.mesh.value (counts D.marked i) = _
  rw [hd,hm,E.count]
  rfl

theorem actual_limit (D : ℕ → Inputs x y P S (Leaves r (tailDepth r)) n) (X : ℕ → ℝ)
    (hn : NullPairs T) (hx : Tendsto X atTop atTop)
    (hX : ∀ l, 192 ≤ X l) (hS : ∀ l i, (E.station i).Supports (D l).mesh (X l))
    (hd : ∀ l, (D l).depth = depth r (tailDepth r)) (hm : ∀ l, (D l).marked = E.matrix (X l)) :
    Tendsto (fun l => dispersion (D l).build.data (Module.finrank ℚ K) (fieldDisc K)) atTop
      (𝓝 (∑ i, E.limit i)) :=
  (E.total_charge hn hx hX hS).congr' (Eventually.of_forall fun l =>
    (E.actual _ _ (hd l) (hm l)).symm)

end Sheet

end Station
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.Sheet.actual
#print axioms Station.Sheet.actual_limit
