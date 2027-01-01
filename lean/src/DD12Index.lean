import DC12Final
import CZ12Product

namespace Erdos366.SingleRuns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7200
open scoped Classical
open Filter Real NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.RunFactors (Closing Singles Slot)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits
variable {β E : Type} [Field E] [NumberField E] {G k e : ℕ}

/-- Data already used to place a level. No assumption about a run,
a step cost, or existence of a prime for the later bands. -/
structure Board (β E : Type) [Field E] [NumberField E] (G k e : ℕ) where
  J : List (Pair β E)
  P : Pair β E → Fin (k+1) → List (Entry β E)
  R : Circles k → ℝ
  C : ℝ
  hc : 0 ≤ C
  he : 0 < e
  nd : J.Nodup
  all : ∀ i, i ∈ J
  ok : ∀ i s, Pattern left width C (P i s)
  blank : ∀ i, P i 0 = []
  good : Good G (log G) C e R
  enum : Gal(E/ℚ) ≃ Fin e

variable (B : Board β E G k e) (s : Fin (k+1))

abbrev lengthOf := size G (budget B.J B.P e k)
abbrev Block := Fin (k-s.val) × Fin B.J.length
abbrev Label := Block B s × Gal(E/ℚ)
abbrev count := (k-s.val) * B.J.length * e

def group (b : Block B s) : Fin k :=
  ⟨s.val + b.1.val, by have := b.1.isLt; omega⟩

def pairOf (b : Block B s) : Pair β E := B.J.get b.2

/-- In increasing slot order the first index is the group, then
the pair, then the position within the run. -/
def serial : Label B s ≃ Fin (count B s) :=
  (Equiv.prodCongr finProdFinEquiv B.enum).trans finProdFinEquiv

theorem serial_value (v : Label B s) :
    (serial B s v).val = (B.enum v.2).val +
      e * (v.1.2.val + B.J.length * v.1.1.val) := rfl

/-- Actual additions proceed in decreasing slot order. There is
one last index for completion, even when the run set is empty. -/
def index : Option (Label B s) ≃ Fin (count B s+1) :=
  ((Equiv.optionCongr (serial B s)).trans (finSuccEquiv _).symm).trans Fin.revPerm

theorem index_last : index B s none = Fin.last (count B s) := by
  change (0 : Fin (count B s+1)).rev = _
  simp

theorem index_some (v : Label B s) :
    index B s (some v) = (serial B s v).succ.rev := rfl

theorem earlier_single (v : Label B s) : index B s (some v) < index B s none := by
  rw [index_some,index_last,Fin.lt_def,Fin.val_last,Fin.val_rev,Fin.val_succ]
  have := (serial B s v).isLt
  omega

theorem reverse_slots (u v : Label B s) :
    index B s (some u) < index B s (some v) ↔ serial B s v < serial B s u := by
  rw [index_some,index_some,Fin.rev_lt_rev]
  simp

theorem last_count (h : s.val = k) : count B s = 0 := by simp [count,h]

end
end Erdos366.SingleRuns
