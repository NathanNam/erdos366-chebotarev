import GridOrders
import GridTrace
import CrossMass

/-! Realize the input and scalar schedules on the same finite grid.
The mass constant is uniform in the symmetric degree. -/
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

theorem steps (x y c d : K) (n J : ℕ) (d₀ : Listing (Aut K)) :
    let A := construct x y c d n J d₀
    (∀ i, grid.Step (A.raw i)) ∧ (∀ j, grid.Step (A.scalars j)) := by
  intro A
  constructor
  · intro i
    refine ⟨grid.positive,grid.increasing,?_,?_⟩
    · intro g m hm u hu
      have h := (grid_pos m).trans_le hu.1
      simp only [Net.raw,dite_eq_left h,dite_eq_left (grid_pos m)]
      exact congrFun (grid_orders_same x y c d n J d₀ (grid_same g m hm u hu h) rfl).1 i
    · intro g u h hu
      simp only [Net.raw,dite_eq_left h]
      exact congrFun (grid_quiet x y c d n J d₀ (grid_off g u h hu)).1 i
  · intro i
    refine ⟨grid.positive,grid.increasing,?_,?_⟩
    · intro g m hm u hu
      have h := (grid_pos m).trans_le hu.1
      simp only [Net.scalars,dite_eq_left h,dite_eq_left (grid_pos m)]
      exact congrFun (grid_orders_same x y c d n J d₀ (grid_same g m hm u hu h) rfl).2 i
    · intro g u h hu
      simp only [Net.scalars,dite_eq_left h]
      exact congrFun (grid_quiet x y c d n J d₀ (grid_off g u h hu)).2 i

theorem total_mass [IsGalois ℚ K] (x y c d : K) (d₀ : Listing (Aut K))
    (hj : 0 < J) (he : Even n) (hn : 1 ≤ n) {L : Type} [Fintype L] :
    let A := construct x y c d n J d₀
    ∀ (D : Inputs x y (Coord n A.S) A.S L n), D.mesh = grid → counts D.marked = A.raw →
    (∑ i, R (counts D.marked i)) ≤ rowConstant K J * 4 * Module.finrank ℚ K * (n:ℝ)^2 := by
  intro A D hm hq
  apply D.size_mass _ (by norm_num : (0:ℝ) ≤ 4) (row_count x y c d d₀ J hn)
  · intro t g i _
    rw [hq]
    exact_mod_cast cap x y c d d₀ hj he t g (D.mesh.z i)
  · rw [hm]
    norm_num [grid]

end
end Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross
#print axioms steps
#print axioms total_mass
