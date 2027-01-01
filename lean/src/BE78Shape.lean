import BD78Joint

namespace Erdos366.ForestGate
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
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.Projection
open Erdos366.SharedEval Erdos366.GuardShift Erdos366.MatchCarry Erdos366.GateHeat
open Erdos366.GateExpansion

/-- Coordinates remain separate for different occurrences of the same input.
The tally charges the sum of their indices to that label. -/
structure Grid (β : Type) where
  key : Type
  finite : Finite key
  rows : List key
  deg : key → ℕ
  ok : key → Bool
  tally : key → β → ℕ

attribute [instance] Grid.finite
variable {β δ : Type} {k : ℕ}

def leafGrid (k : ℕ) (d : β → ℕ) (b : β) : Grid β where
  key := Fin (k+1)
  finite := inferInstance
  rows := List.finRange (k+1)
  deg i := i.val
  ok i := decide (i.val < d b)
  tally i a := if a = b then i.val else 0

def merge (L M : Grid β) : Grid β where
  key := L.key × M.key
  finite := inferInstance
  rows := pairs L.rows M.rows
  deg p := L.deg p.1 + M.deg p.2
  ok p := L.ok p.1 && M.ok p.2
  tally p a := L.tally p.1 a + M.tally p.2 a

def layout (k : ℕ) (d : β → ℕ) : Tree β δ → Grid β
  | .leaf _ b => leafGrid k d b
  | .node _ _ l r => merge (layout k d l) (layout k d r)

theorem index_total [Fintype β] (k : ℕ) (d : β → ℕ) (r : Tree β δ)
    (p : (layout k d r).key) :
    (layout k d r).deg p = ∑ i, (layout k d r).tally p i := by
  induction r with
  | leaf B b => simp [layout,leafGrid]
  | node J g l r il ir =>
    change (layout k d l).deg p.1 + (layout k d r).deg p.2 =
      ∑ i, ((layout k d l).tally p.1 i + (layout k d r).tally p.2 i)
    rw [Finset.sum_add_distrib,il,ir]

theorem independent_of_tally (k : ℕ) (d : β → ℕ) (r : Tree β δ)
    (p : (layout k d r).key) (e : ∀ i, (layout k d r).tally p i < d i) :
    (layout k d r).ok p = true := by
  induction r with
  | leaf B b => simpa [layout,leafGrid] using e b
  | node J g l r il ir =>
    change ( _ && _ ) = true
    apply Bool.and_eq_true_iff.mpr
    exact ⟨il p.1 (fun i => lt_of_le_of_lt (Nat.le_add_right ..) (e i)),
           ir p.2 (fun i => lt_of_le_of_lt (Nat.le_add_left ..) (e i))⟩

end
end Erdos366.ForestGate
