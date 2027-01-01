import BN78Basis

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

abbrev Batch (P : ∀ v, PlaceData (F v)) (n : V → ℕ) := ∀ v, Cut (P v) (n v)

/-- The local alphabet hypothesis of the source. The full transformed
vector is retained, including all digits beyond the independent prefix. -/
structure AlphabetData (P : ∀ v, PlaceData (F v)) (d : β → V → ℕ) where
  letters : β → Type
  value : ∀ b, letters b → ∀ v, (P v).O
  bij : ∀ b, Function.Bijective (fun x : letters b =>
    fun v => reduceAt (P v) (d b v) (value b x v))

variable (A : AlphabetData P d)

def reword (b : β) : Words F (d b) ≃ A.letters b :=
  (Equiv.piCongrRight (fun v => wordEquiv (P v) (d b v))).trans
    (Equiv.ofBijective _ (A.bij b)).symm

def original (b : β) (w : Words F (d b)) (v : V) : (P v).O := A.value b (reword A b w) v

theorem digit_prefix (b : β) (w : Words F (d b)) (v : V) (i : Fin (d b v)) :
    digit (P v) (original A b w v) i.val = w v i := by
  let e := Equiv.ofBijective _ (A.bij b)
  have eq : reduceAt (P v) (d b v) (original A b w v) = wordMap (P v) (d b v) (w v) :=
    congrFun (e.apply_symm_apply (fun v => wordMap (P v) (d b v) (w v))) v
  change _ = wordEquiv (P v) (d b v) (w v) at eq
  have f := congrArg (wordEquiv (P v) (d b v)).symm eq
  rw [digit_mk,Equiv.symm_apply_apply] at f
  exact congrFun f i

def truncate (P : ∀ v, PlaceData (F v)) (a : Slot n) :
    Batch P n →+* Cut (P a.1) (a.2.val+1) :=
  (Ideal.Quotient.factor (show powerIdeal (P a.1) (n a.1) ≤ powerIdeal (P a.1) (a.2.val+1)
    from Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ a.2.isLt))).comp
    (Pi.evalRingHom (fun v => Cut (P v) (n v)) a.1)

def fullWord (A : AlphabetData P d) (n : V → ℕ) (x : Key F d) : Batch P n :=
  fun v => reduceAt (P v) (n v) (original A x.1 x.2 v)

theorem projected (n : V → ℕ) (a : Slot n) (x : Key F d) :
    truncate P a (fullWord A n x) =
      reduceAt (P a.1) (a.2.val+1) (original A x.1 x.2 a.1) := rfl

end
end Erdos366.AgreeGate
