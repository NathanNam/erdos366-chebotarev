import SK155End
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

open Global366.SlotEnergy.Component
variable (b : Stage d)

/-- Outside the common mesh every level product is empty and every
rescaling exponent is zero. This holds even without a padding hypothesis. -/
theorem transformedOff (g : Gal(E/ℚ)) (u : ℝ) (hu : 0 < u)
    (hu' : u ∉ Set.Ico (d.mesh.z 0) (d.mesh.z d.mesh.N)) :
    transformedDet d b g u = 1 := by
  have hz (i : P) : counts d.marked i g u = 0 := (d.step i).off_grid g u hu hu'
  have hs : univ.sup (fun i => counts d.marked i g u) = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Finset.sup_le fun i _ => le_of_eq (hz i)
  rw [transformedDet,RowSystem.multDet,hs]
  simp [hz]

/-- Absolute values are constant on the half-open cells. The determinant
may change sign when the level bases use different index equivalences. -/
theorem graphNuCells (hD : d.Regular) (p : Nat.Primes) (v : PPlace E p.val) :
    graphNu d b p v = ∑ g : Gal(E/ℚ), ∑ m ∈ range d.mesh.N,
      -Real.log (v.val.abv (g (transformedDet d b g (d.mesh.z m)))) *
        (1/d.mesh.z m - 1/d.mesh.z (m+1)) := by
  unfold graphNu
  refine sum_congr rfl fun g _ => ?_
  refine (Component.step_integral d.mesh
    (fun u => -Real.log (v.val.abv (g (transformedDet d b g u)))) ?_ ?_).2
  · intro m hm u hu
    rw [stage_det_on_cell d b hD g ⟨m,hm⟩ u hu p v]
  · intro u hu hu'
    simp [transformedOff d b g u hu hu']

/-- Both the normalized determinant logarithm and the rescaling correction
are constant on each half-open cell. -/
theorem transformedAvgCell (hD : d.Regular) (hp : padded d b)
    (g : Gal(E/ℚ)) (m : ℕ) (hm : m < d.mesh.N) (u : ℝ)
    (hu : u ∈ Set.Ico (d.mesh.z m) (d.mesh.z (m+1))) :
    RowSystem.avgLog (transformedDet d b g u) =
      RowSystem.avgLog (transformedDet d b g (d.mesh.z m)) := by
  have hz : 0 < d.mesh.z m := d.mesh.positive.trans_le
    (d.mesh.increasing.monotoneOn (Nat.zero_le _) hm.le (Nat.zero_le _))
  have hc (i : P) := (d.step i).on_cell g m hm u hu
  have hl := slotLog_same d.rows g (hz.trans_le hu.1) hz hc
    (orders_steps d.mesh d.rows d.step d.scalarStep g m hm u hu) (hD g m hm u hu)
  rw [d.rows.slotLog_multDet,d.rows.slotLog_multDet] at hl
  unfold transformedDet
  rw [avgLogQuotient (d.rows.multDet_ne g u) b.a (fun i => (hp.1 i).1),
      avgLogQuotient (d.rows.multDet_ne g (d.mesh.z m)) b.a (fun i => (hp.1 i).1),hl]
  simp only [hc]

theorem graphLogCells (hD : d.Regular) (hp : padded d b) :
    graphLog d b = ∑ g : Gal(E/ℚ), ∑ m ∈ range d.mesh.N,
      RowSystem.avgLog (transformedDet d b g (d.mesh.z m)) *
        (1/d.mesh.z m - 1/d.mesh.z (m+1)) := by
  unfold graphLog
  refine sum_congr rfl fun g _ => ?_
  refine (Component.step_integral d.mesh
    (fun u => RowSystem.avgLog (transformedDet d b g u))
    (transformedAvgCell d b hD hp g) ?_).2
  intro u hu hu'
  simp [transformedOff d b g u hu hu',RowSystem.avgLog]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.graphNuCells
#print axioms Erdos366.Skeleton.Neutral.graphLogCells
