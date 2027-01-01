import FlagForm
import FlagIntegral
import FlagOperator

/-! Build regular presentations from packet orders and graded flag data.
This construction does not take a determinant, a volume, an operator
bound, triangular lifts, or any error estimates as inputs. -/
namespace Global366.SlotEnergy.Component
open GainLink.Packet
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
variable {K P S L : Type} [Field K] [NumberField K] [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {x y : K} {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}

theorem Plan.cells (F : Plan x y n q f) (D : Mesh)
    (hp : ∀ j, D.Step (q j)) (hf : ∀ s, D.Step (f s)) :
    ∀ g m, m < D.N → ∀ u ∈ Set.Ico (D.z m) (D.z (m+1)),
      F.rows.finalRows g u = F.rows.finalRows g (D.z m) := by
  intro g m hm u hu
  have he : (fun j => q j g u) = (fun j => q j g (D.z m)) :=
    funext fun j => (hp j).on_cell g m hm u hu
  change F.last g u = F.last g (D.z m)
  unfold Plan.last
  rw [he,orders_steps D F.rows hp hf g m hm u hu]

structure Inputs (x y : K) (P S L : Type) [Fintype P] [Fintype S] [Fintype L] (n : ℕ) where
  mesh : Mesh
  someRows : 1 ≤ Fintype.card P
  twoLeaves : 2 ≤ Fintype.card L
  depth : L → ℕ
  positive : ∀ l, 0 < depth l
  kraft : (∑ l, ((2:ℝ)^depth l)⁻¹) = 1
  marked : Marks K P L
  scalar : S → Profile (Aut K)
  leafStep : ∀ j l, mesh.Step (indicator marked j l)
  scalarStep : ∀ s, mesh.Step (scalar s)
  flag : Plan x y n (counts marked) scalar

namespace Inputs
variable (D : Inputs x y P S L n)

theorem step (j : P) : D.mesh.Step (counts D.marked j) :=
  counts_step D.marked j (D.leafStep j)

def build : Presentation x y P S L n where
  mesh := D.mesh
  someRows := D.someRows
  twoLeaves := D.twoLeaves
  depth := D.depth
  positive := D.positive
  kraft := D.kraft
  marked := D.marked
  scalar := D.scalar
  leafStep := D.leafStep
  scalarStep := D.scalarStep
  rows := D.flag.rows
  form := D.flag.form
  logInt := integrable_steps D.mesh D.flag.rows D.step D.scalarStep
    (D.flag.cells D.mesh D.step D.scalarStep)
  Λ := boundHS D.flag.rows
  bound := operator_bound D.flag.rows


theorem regular : D.build.Regular :=
  D.flag.cells D.mesh D.step D.scalarStep

end Inputs
end
end Global366.SlotEnergy.Component
#print axioms Global366.SlotEnergy.Component.Plan.cells
#print axioms Global366.SlotEnergy.Component.Inputs.build
#print axioms Global366.SlotEnergy.Component.Inputs.regular
