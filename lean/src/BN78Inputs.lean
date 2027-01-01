import BN78Table

namespace Erdos366.AgreeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}
open Erdos366.JointGate Erdos366.VectorGate Erdos366.RawPacket Erdos366.QuotientTerm
open Erdos366.BinaryGate Erdos366.DigitMotion 
open Erdos366.FreshGate (ambient)
variable {V β : Type} {F : V → Type} [∀ v, Field (F v)]
    {P : ∀ v, PlaceData (F v)} {n : V → ℕ} {d : β → V → ℕ}

theorem maps_agree (P : ∀ v, PlaceData (F v)) (a : Slot n) :
    Compatible (α := α) (R := fun _ => Cut (P a.1) (a.2.val+1)) (F := fun _ => F a.1)
      (mult P n) (cross F n) a.2.val (project P a) (coeff F n a) := by
  refine ⟨fun _ _ x y => map_mul (truncate P a) x y,?_⟩
  intro _ _ x y j hj
  exact coefficient_law (K := n) (E := fun v (_ : Unit) => F v)
    a.1 j (lt_of_le_of_lt hj a.2.isLt) () x y

variable [Fintype V] [Fintype β] [∀ v, Fintype (F v)]
    {tag : β → Sector} {s : Tree β Unit} {S : Shape} {J : Sector} {δ B h : ℝ}

theorem leaf_equation (A : AlphabetData P d) (a : Slot n) (b : β) (i : α)
    (y : ∀ b, Words F (d b)) :
    project P a i (table A n (basisCode F d b (decode (alphabet F d) y b))) =
      ((List.finRange (a.2.val+1)).map fun j => uniform (P a.1) a.2.val ^ j.val *
        lifts A a b j.val i (y b)).sum := by
  rw [decoded,table_key]
  exact (projected A n a ⟨b,y b⟩).trans (truncated_sum (P a.1) a.2.val (original A b (y b) a.1))

theorem field_equation (A : AlphabetData P d) (a : Slot n) (b : β) (i : α)
    (y : ∀ b, Words F (d b)) (j : ℕ) (hj : j ≤ a.2.val) :
    coeff F n a j i (encode F d n (basisCode F d b (decode (alphabet F d) y b))) =
      if j < d b a.1 then residue (P a.1) a.2.val (lifts A a b j i (y b)) else 0 := by
  rw [decoded]
  have e : encode F d n (basisCode F d b (y b)) = extendWord F d n ⟨b,y b⟩ := by
    change (∑ x : Key F d, basisCode F d b (y b) x • extendWord F d n x) = _
    rw [Finset.sum_eq_single (⟨b,y b⟩ : Key F d)]
    · simp [basisCode]
    · intro x _ h
      simp [basisCode,h]
    · simp
  rw [e]
  change (if h : j < n a.1 then extendWord F d n ⟨b,y b⟩ a.1 ⟨j,h⟩ else 0) = _
  rw [dite_eq_left (lt_of_le_of_lt hj a.2.isLt)]
  change atIndex (y b a.1) j = _
  by_cases f : j < d b a.1
  · rw [ite_eq_left f,atIndex,dite_eq_left f,lifts,residue_rep]
    exact (digit_prefix A b (y b) a.1 ⟨j,f⟩).symm
  · rw [ite_eq_right f,atIndex,dite_eq_right f]

end
end Erdos366.AgreeGate
