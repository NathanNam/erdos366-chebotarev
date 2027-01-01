import BL78Code

namespace Erdos366.JointGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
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

open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.BinaryGate Erdos366.RecursiveGate
open Erdos366.RawPacket Erdos366.DigitMotion Erdos366.VectorGate

variable {V β : Type} [Fintype V] [Fintype β] {F : V → Type}
    [∀ v, Field (F v)] [∀ v, Fintype (F v)] {I J : Sector}
    {tag : β → Sector} {d : β → V → ℕ} {s : Tree β Unit} {n N : V → ℕ}

abbrev Key (F : V → Type) (d : β → V → ℕ) := Σ b, Words F (d b)

def basisCode (F : V → Type) (d : β → V → ℕ) (b : β)
    (w : Words F (d b)) (x : Key F d) : ℤ := if x = ⟨b,w⟩ then 1 else 0

variable (F : V → Type) [∀ v, Field (F v)] [∀ v, Fintype (F v)]
    (d : β → V → ℕ) (N : V → ℕ)

def extract (b : β) (z : Key F d → ℤ) : Words F (d b) :=
  ∑ w : Words F (d b), z ⟨b,w⟩ • w

omit [Fintype β] in
theorem extract_word (b : β) (w : Words F (d b)) :
    extract F d b (basisCode F d b w) = w := by
  unfold extract
  rw [Finset.sum_eq_single w]
  · simp [basisCode]
  · intro x _ h
    simp [basisCode,h]
  · simp

omit [Fintype β] in
theorem alphabet : Codes (A := fun b => Words F (d b)) (basisCode F d) d (extract F d) := by
  intro b
  have a : extract F d b ∘ basisCode F d b = id := funext (extract_word F d b)
  rw [a]
  exact Function.bijective_id

def extendWord (x : Key F d) : RawRows F N :=
  fun v => packIn (F v) (d x.1 v) (N v) (x.2 v) ()

def encode : (Key F d → ℤ) →+ RawRows F N where
  toFun z := ∑ x : Key F d, z x • extendWord F d N x
  map_zero' := by simp
  map_add' z w := by simp [add_smul,Finset.sum_add_distrib]

theorem padded (u : Ultrafilter α) :
    Pads u (basisCode F d) (extract F d) (fun _ => encode F d N) := by
  filter_upwards with i
  intro b w v
  rw [extract_word]
  change (∑ x : Key F d, basisCode F d b w x • extendWord F d N x) v = _
  rw [Finset.sum_eq_single (⟨b,w⟩ : Key F d)]
  · simp [basisCode,extendWord]
  · intro x _ h
    simp [basisCode,h]
  · simp

end
end Erdos366.JointGate
