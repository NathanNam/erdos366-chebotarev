import SinkTape
import SinkAll
import SinkLabels
import SinkMixed
import SinkResidue

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open GainLink.Packet GainLink NumberField Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
variable {K : Type} [Field K] [NumberField K] {M Z k t : ℕ} {X : ℝ}

/-- Upper and lower prescriptions on every cell, with one choice per automorphism.
An equality on just one cell need not make its whole side fixed. -/
structure Ask (K : Type) [Field K] [NumberField K] (Z : ℕ) where
  H : Port → ℕ
  L : Port → ℕ
  high : Aut K → Bool
  ordered : L ≤ H
  cap : ∀ i, H i ≤ Z

namespace Ask
variable (R : Ask K Z)

def varies (b : Bool) := ∃ i : Port, i.1 = b ∧ R.L i < R.H i
def select (i : Port) (g : Aut K) := R.varies i.1 ∧ R.high g = true
def goal (i : Port) (g : Aut K) := if R.high g then R.H i else R.L i
def bump (i : Port) (g : Aut K) := if R.select i g then Z else 0
def top (i : Port) := if R.varies i.1 then R.L i + Z else R.H i

theorem fixed (i : Port) (h : ¬ R.varies i.1) : R.L i = R.H i :=
  le_antisymm (R.ordered i) (le_of_not_gt fun hu => h ⟨i,rfl,hu⟩)

theorem top_le (i : Port) : R.H i ≤ R.top i ∧ R.top i ≤ 2*Z := by
  have ha := R.cap i
  have hb : R.L i ≤ R.H i := R.ordered i
  unfold top
  split <;> omega

def first : Request K (2*Z) where
  h := fun _ => Z
  l := fun _ => Z
  b := R.H
  y := fun _ _ => Z
  above := R.cap
  low := fun _ _ => le_rfl
  high := fun _ _ => le_rfl
  ordered := le_rfl
  bound := fun _ => by omega

def second : Request K (2*Z) where
  h := R.top
  l := R.H
  b := R.L
  y := fun i g => if R.high g then R.top i else R.H i
  above := R.ordered
  low := fun i _ => by split; exact (R.top_le i).1; exact le_rfl
  high := fun i _ => by split; exact le_rfl; exact (R.top_le i).1
  ordered := fun i => (R.top_le i).1
  bound := fun i => (R.top_le i).2

def surplus (b : Bool) : Request K (2*Z) := if b then R.second else R.first

theorem table (i : Port) (g : Aut K) :
    min (R.H i) (R.L i + R.bump i g) = R.goal i g ∧
    max (R.H i) (R.L i + R.bump i g) = R.second.y i g := by
  have ha := R.cap i
  have hb : R.L i ≤ R.H i := R.ordered i
  by_cases hv : R.varies i.1
  · cases hh : R.high g <;> simp [second,goal,bump,select,top,hv,hh] <;> omega
  · cases hh : R.high g <;> simp [second,goal,bump,select,top,hv,hh,R.fixed i hv]
end Ask

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
#print axioms Ask.top_le
#print axioms Ask.table
