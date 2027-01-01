import BN78Alphabet
import BN78Maps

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

def mult (P : ∀ v, PlaceData (F v)) (n : V → ℕ) (_ : Unit) (_ : α) :
    Batch P n →+ Batch P n →+ Batch P n := AddMonoidHom.mul

def project (P : ∀ v, PlaceData (F v)) (a : Slot n) (_ : α) := (truncate P a).toAddMonoidHom

def coeff (F : V → Type) [∀ v, Field (F v)] (n : V → ℕ) (a : Slot n) (j : ℕ) (_ : α) :=
  getCoeff n (fun v (_ : Unit) => F v) a.1 j ()

def lifts (A : AlphabetData P d) (a : Slot n) (b : β) (j : ℕ) (_ : α)
    (w : Words F (d b)) : Cut (P a.1) (a.2.val+1) :=
  reduceAt (P a.1) (a.2.val+1)
    ((P a.1).rep (digit (P a.1) (original A b w a.1) j))

theorem lift_independent (A : AlphabetData P d) (a : Slot n) :
    Erdos366.ForestGate.localLift (α := α) (R := fun _ => Cut (P a.1) (a.2.val+1))
      (lifts A a) a.1 := by
  intro b j hj
  refine ⟨fun _ x => reduceAt (P a.1) (a.2.val+1) ((P a.1).rep x),fun _ w => ?_⟩
  unfold lifts
  exact congrArg (fun x => reduceAt (P a.1) (a.2.val+1) ((P a.1).rep x))
    (digit_prefix A b w a.1 ⟨j,hj⟩)
variable [Fintype V] [Fintype β] [∀ v, Fintype (F v)]
    {tag : β → Sector} {s : Tree β Unit} {S : Shape} {J : Sector} {δ B h : ℝ}

def table (A : AlphabetData P d) (n : V → ℕ) : (Key F d → ℤ) →+ Batch P n where
  toFun z := ∑ x : Key F d, z x • fullWord A n x
  map_zero' := by simp
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]

theorem table_key (A : AlphabetData P d) (n : V → ℕ) (b : β) (w : Words F (d b)) :
    table A n (basisCode F d b w) = fullWord A n ⟨b,w⟩ := by
  change (∑ x : Key F d, basisCode F d b w x • fullWord A n x) = _
  rw [Finset.sum_eq_single (⟨b,w⟩ : Key F d)]
  · simp [basisCode]
  · intro x _ h
    simp [basisCode,h]
  · simp

omit [Fintype β] in
theorem decoded (w : ∀ b, Words F (d b)) (b : β) : decode (alphabet F d) w b = w b := by
  let e := Equiv.ofBijective _ (alphabet F d b)
  change e.symm (w b) = w b
  apply e.injective
  rw [Equiv.apply_symm_apply]
  exact (extract_word F d b (w b)).symm

end
end Erdos366.AgreeGate
