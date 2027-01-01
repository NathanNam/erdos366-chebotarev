import PadSupplyRows
import CarryFamily

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
variable {K : Type} [Field K] [NumberField K] {M : ℕ}
namespace Station

variable {P S : Type} [Fintype P] [Fintype S] {T : Slots K M}
  {r n : ℕ} {x y : K}

namespace Sheet
variable (E : Sheet T P r)

def inputs (hr : 0 < r) (hP : 1 ≤ Fintype.card P) (X : ℝ) (D : Mesh)
    (hs : ∀ i, (E.station i).Supports D X)
    (f : S → Prof K) (hf : ∀ a, D.Step (f a))
    (F : Plan x y n (E.sourceOrders X) f) :
    Inputs x y P S (Leaves r (tailDepth r)) n where
  mesh := D
  someRows := hP
  twoLeaves := capacity r (tailDepth r) hr
  depth := depth r (tailDepth r)
  positive := positive hr
  kraft := kraft r (tailDepth r)
  marked := E.matrix X
  scalar := f
  leafStep := E.step hs
  scalarStep := hf
  flag := by
    rw [E.count]
    exact F

variable (hr : 0 < r) (hP : 1 ≤ Fintype.card P) (X : ℝ) (D : Mesh)
    (hs : ∀ i, (E.station i).Supports D X)
    (f : S → Prof K) (hf : ∀ a, D.Step (f a))
    (F : Plan x y n (E.sourceOrders X) f)

theorem realized :
    let A := E.inputs hr hP X D hs f hf F
    A.mesh = D ∧ A.scalar = f ∧ A.depth = depth r (tailDepth r) ∧
      A.marked = marks (fun i => (E.s i).val) (T.bits E.d X) ∧
      counts A.marked = E.sourceOrders X :=
  ⟨rfl,rfl,rfl,rfl,E.count X⟩

omit [Fintype P] in
include hs in
theorem mass (i : P) :
    R (E.sourceOrders X i) ≤ Fintype.card (Aut K) * ((3057:ℝ) * copies r) := by
  have h : D.Step (E.sourceOrders X i) := by
    rw [← E.count]
    exact counts_step (E.matrix X) i (E.step hs i)
  exact mass_one D _ h (hs i).start.ge _ (by positivity)
    (fun g j _ => by exact_mod_cast E.peak X i g (D.z j))
end Sheet

end Station
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Station.Sheet.realized
#print axioms Station.Sheet.mass
