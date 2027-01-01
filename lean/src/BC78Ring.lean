import BC78Gate

namespace Erdos366.GateExpansion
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
variable {α : Type} {u : Ultrafilter α} {T : Series u} {W : World T}
    {I J B C : Sector} {H : ℝ}
variable {R : α → Type} [∀ i, CommRing (R i)]
    {F : α → Type} [∀ i, Field (F i)]
    {t : ∀ i, R i} {k : ℕ} {L M : List ℕ}
    {x y : ℕ → W.Val R} {flag : ℕ × ℕ → Bool}

def slot (p : ℕ × ℕ) (b : Bool) := if b then p.2 else p.1
def degree (p : ℕ × ℕ) := p.1 + p.2

theorem slot_total (p : ℕ × ℕ) : indexSum slot p = degree p := by
  simp [indexSum,slot,degree,add_comm]

def timesPower (W : World T) (t : ∀ i, R i) (n : ℕ) (a : W.Val R) : W.Val R :=
  fun i z => t i ^ n * a i z

def digits (W : World T) (t : ∀ i, R i) (L : List ℕ) (x : ℕ → W.Val R) : W.Val R :=
  (L.map fun a => timesPower W t a (x a)).sum

def term (W : World T) (x y : ℕ → W.Val R) (p : ℕ × ℕ) : W.Val R :=
  x p.1 * y p.2

def scaled (W : World T) (t : ∀ i, R i) (x y : ℕ → W.Val R) (p : ℕ × ℕ) : W.Val R :=
  timesPower W t (degree p) (term W x y p)

theorem ring_expand (W : World T) (t : ∀ i, R i) (L M : List ℕ) (x y : ℕ → W.Val R) :
    digits W t L x * digits W t M y = ((pairs L M).map (scaled W t x y)).sum := by
  let m : ∀ i, R i →+ R i →+ R i := fun _ => AddMonoidHom.mul
  have e := raw_expand m L M (fun a => timesPower W t a (x a)) (fun b => timesPower W t b (y b))
  refine e.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  funext i p
  change t i ^ a.1 * x a.1 i p * (t i ^ a.2 * y a.2 i p) =
    t i ^ (a.1 + a.2) * (x a.1 i p * y a.2 i p)
  rw [pow_add]
  ring

theorem val_sum {A : Type} {G : α → Type} [∀ i, AddCommGroup (G i)]
    (L : List A) (f : A → W.Val G) (i : α) (z : W.Ω) :
    (L.map f).sum i z = (L.map fun a => f a i z).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons,Pi.add_apply,Pi.add_apply,ih]
    rfl

end
end Erdos366.GateExpansion
