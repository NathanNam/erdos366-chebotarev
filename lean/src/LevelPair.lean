import LevelGrid
import LevelLegal

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open GainLink.Packet GainLink NumberField Finset Interlace Station
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
variable {K : Type} [Field K] [NumberField K] {M n j Z : ℕ}

/-- A single phase clips each end independently. For an increase both
lists have the same lower endpoint, for a decrease the same upper one. -/
structure Window (n : ℕ) where
  lo : ℕ
  hi : ℕ
  bound : hi ≤ n/2

def Window.row (w : Window n) (p : Spec) (i : Fin (n+1)) := p.clip n w.lo w.hi i

structure Change (n : ℕ) where
  before : Window n
  after : Window n
  up : Bool
  common : if up then before.lo = after.lo else before.hi = after.hi

namespace Change
variable (D : Change n) (i : Fin (n+1))

def need : Prop := ∃ u : Freq, D.before.row (traceSpec u) i ≠ D.after.row (traceSpec u) i

def endAt (supply : Bool) := if supply then D.after else D.before

def guardAt (p : Spec) :=
  if D.up then p.bottom n D.before.lo else p.ceiling n D.after.hi

def line (supply : Bool) (p : Spec) := (D.endAt supply).row p i

theorem bracket (supply : Bool) (p : Spec) :
    if D.up then D.guardAt p ≤ D.line i supply p else D.line i supply p ≤ D.guardAt p := by
  have h := D.common
  have h₁ := p.inside n D.before.lo D.before.hi i
  have h₂ := p.inside n D.after.lo D.after.hi i
  cases hu : D.up <;> cases supply <;>
    simp only [hu,Bool.false_eq_true,ite_false,ite_true,guardAt,line,endAt,Window.row] at h ⊢
  · rw [← h]; exact h₁.2
  · exact h₂.2
  · exact h₁.1
  · rw [h]; exact h₂.1

def pick (supply : Bool) (b : Bool) (a : Port) : ℕ :=
  if D.need i then
    if a.1 = true ∧ b = D.up then D.line i supply (viewAt a)
    else D.guardAt (viewAt a)
  else 0

theorem bounds (supply : Bool) (a : Port) :
    D.pick i supply false a ≤ D.pick i supply true a ∧ D.pick i supply true a ≤ 2*n := by
  have hb := D.bracket i supply (viewAt a)
  have ht := top_le ⟨grid.z a.2,grid_pos _⟩ (D.endAt supply).bound
  have hl : D.line i supply (viewAt a) ≤ 2*n :=
    ((viewAt a).inside n _ _ i).2.trans ht
  have hg : D.guardAt (viewAt a) ≤ 2*n := by
    unfold guardAt
    split
    · exact (Nat.sub_le _ _).trans (base_le ⟨grid.z a.2,grid_pos _⟩ n)
    · exact top_le ⟨grid.z a.2,grid_pos _⟩ D.after.bound
  unfold pick
  cases hu : D.up <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at hb ⊢ <;>
    split_ifs <;> first | omega | simp_all

def ask (hc : 2*n ≤ Z) (h : Aut K) (supply : Bool) : Ask K Z where
  H := D.pick i supply true
  L := D.pick i supply false
  high g := if g = h then D.up else !D.up
  ordered a := (D.bounds i supply a).1
  cap a := (D.bounds i supply a).2.trans hc

theorem single (hc : 2*n ≤ Z) (h : Aut K) (supply : Bool) :
    oneSide (D.ask i hc h supply) := by
  intro a ha
  simp [ask,pick,ha]

end Change

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
#print axioms Change.bracket
#print axioms Change.bounds
#print axioms Change.single
