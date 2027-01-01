import BA78Ring


namespace Erdos366.MatchCarry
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

variable {D R : Type} [CommRing R] {t : R} {j : ℕ}

/-- After multilinear expansion n is the sum of the indices of a choice.
Independent marks which choices never exceed an independent range. -/
def keepTerms (n : D → ℕ) (independent : D → Bool) (j : ℕ) (L : List D) :=
  L.filter fun a => decide (n a = j) && independent a

def offTerms (n : D → ℕ) (independent : D → Bool) (j : ℕ) (L : List D) :=
  L.filter fun a => decide (n a < j) || (decide (n a = j) && !independent a)

theorem split_terms (zero : t^(j+1) = 0) (n : D → ℕ) (b : D → Bool) (L : List D)
    (r : D → R) :
    (L.map fun a => t^(n a) * r a).sum =
      ((offTerms n b j L).map fun a => t^(n a) * r a).sum +
      ((keepTerms n b j L).map fun a => t^j * r a).sum := by
  induction L with
  | nil => simp [offTerms,keepTerms]
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons,ih]
    unfold offTerms keepTerms
    rcases lt_trichotomy (n a) j with h | h | h
    · simp [h,h.ne,add_assoc]
    · cases hb : b a <;> simp [h,hb,add_assoc,add_left_comm]
    · have vanish : t^(n a) = 0 := by
        obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ n a from h)
        rw [hp,pow_add,zero,zero_mul]
      simp [h.ne',h.not_gt,vanish]

end
end Erdos366.MatchCarry
