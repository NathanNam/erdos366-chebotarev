import BD78Board

namespace Erdos366.DoubleGate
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
variable {E U : Type} [CommRing E] [Field U] {k : ℕ}

theorem crop {l : Fin 3 → ℕ} {j : ℕ} (hj : j ≤ k) :
    keepChild l k j = diagonal (l 0) (l 1) j := by
  let f := fun p => decide (degree p = j) && chooseTwo l p
  have s : keepChild l j j = diagonal (l 0) (l 1) j := by
    have e := diagonal_eq (fun b (_ : Unit) => if b then l 1 else l 0) () j
    have h : independentChoice (fun b (_ : Unit) => if b then l 1 else l 0) () slot =
        chooseTwo l := by
      funext p
      simp [independentChoice,slot,chooseTwo]
    rw [h] at e
    exact e
  rw [← s]
  suffices ∀ n, keepChild l (j+n) j = keepChild l j j by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hj
    exact this n
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Eq.trans ?_ ih
    let m := j+n+1
    change (pairs (List.range (m+1)) (List.range (m+1))).filter f =
      (pairs (List.range m) (List.range m)).filter f
    have step (a b : ℕ) (hh : a = m ∨ b = m) : f (a,b) = false := by
      have ne : a+b ≠ j := by unfold m at *; omega
      simp [f,degree,ne]
    unfold pairs
    rw [List.range_succ,List.flatMap_append,List.filter_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
    have hn : ((List.range m ++ [m]).map (fun b => (m,b))).filter f = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro p hp
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp
      simp only [step m b (Or.inl rfl),Bool.false_eq_true,not_false_eq_true]
    rw [hn,List.append_nil,List.filter_flatMap,List.filter_flatMap]
    apply congrArg (fun g => (List.range m).flatMap g)
    funext a
    simp [List.filter_append,step a m (Or.inr rfl)]

theorem first_field (q : E →+* U) (l : Fin 3 → ℕ) (a b : ℕ → E) {j : ℕ} (hj : j ≤ k) :
    collectF k q l j (outer k a b) =
      ((diagonal (l 0) (l 1) j).map fun p => q (a p.1) * q (b p.2)).sum := by
  rw [← crop (l := l) hj]
  change ((keepChild l k j).map fun p => q (outer k a b (atPair k p))).sum = _
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [entry a b (List.mem_filter.mp hp).1,map_mul]

end
end Erdos366.DoubleGate
