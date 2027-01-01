import BB78Gate


namespace Erdos366.GateHeat
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection
open Erdos366.SharedEval
open Erdos366.GuardShift
open Erdos366.MatchCarry

variable {β δ : Type} {I : Sector} {r : Tree β δ}

/-- The scalar recursion can be run even with signed leaf data. -/
def treeLevel (d : β → ℝ) : Tree β δ → ℝ
  | .leaf _ n => d n
  | .node J _ l r => heat (rootSector l) J (rootSector r) (treeLevel d l) (treeLevel d r)

def Situated (I : Sector) : Tree β δ → Prop
  | .leaf B _ => B ≤ I
  | .node J _ l r => J ≤ I ∧ Between (rootSector l) J (rootSector r) ∧
      Situated I l ∧ Situated I r

theorem situated_of_ordered (ho : Ordered I r) : Situated I r := by
  induction r with
  | leaf => exact ho
  | node _ _ _ _ il ir =>
    exact ⟨ho.1,Or.inl ⟨ho.2.1.1,ho.2.1.2.1⟩,il ho.2.2.1,ir ho.2.2.2⟩

theorem ambient (h : Situated I r) : rootSector r ≤ I := by
  cases r with
  | leaf => exact h
  | node => exact h.1
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {m : δ → ∀ i, G i →+ G i →+ G i} {v : β → W.Val G} {z : W.Val G}

/-- The tap is on the actual realized root in the given world. -/
theorem tree_heat {d : β → ℝ} (ho : Situated I r)
    (leaves : Leaves (fun B n => W.Has (Probe.tap (up (d n)) : Probe T B G) (v n)) r)
    (ev : Realizes W I m v r z) :
    W.Has (Probe.tap (up (treeLevel d r)) : Probe T (rootSector r) G) z := by
  induction r generalizing z with
  | leaf B n =>
    change z = v n at ev
    subst z
    exact leaves
  | node J f l r il ir =>
    obtain ⟨x,y,u,w,j⟩ := ev
    have hx := il ho.2.2.1 leaves.1 u
    have hy := ir ho.2.2.2 leaves.2 w
    exact (lemma_6_10 ho.2.1 (ambient ho.2.2.1) (ambient ho.2.2.2) ho.1 (m f) hx hy).2.1 z j

end
end Erdos366.GateHeat
