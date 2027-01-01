import BC78Field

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

variable {q : ∀ i, R i →+* F i}

/-- Additive top-layer embedding. No multiplicative section of q is used. -/
def injectTop (q : ∀ i, R i →+* F i) (t : ∀ i, R i) (k : ℕ)
    (sur : ∀ i, Function.Surjective (q i)) (md : ∀ i a, q i a = 0 ↔ t i ∣ a)
    (last : ∀ i, t i ^ k ≠ 0) (zero : ∀ i, t i ^ (k+1) = 0) (i : α) :
    F i →+ R i := top_digit (truncation (q i) (sur i) (md i) (last i) (zero i))

theorem injective_top (sur : ∀ i, Function.Surjective (q i)) (md : ∀ i a, q i a = 0 ↔ t i ∣ a)
    (last : ∀ i, t i ^ k ≠ 0) (zero : ∀ i, t i ^ (k+1) = 0) (i : α) :
    Function.Injective (injectTop q t k sur md last zero i) :=
  top_injective (truncation (q i) (sur i) (md i) (last i) (zero i))

theorem layer_split (sur : ∀ i, Function.Surjective (q i)) (md : ∀ i a, q i a = 0 ↔ t i ∣ a)
    (last : ∀ i, t i ^ k ≠ 0) (zero : ∀ i, t i ^ (k+1) = 0)
    (flag : ℕ × ℕ → Bool) (L M : List ℕ) (x y : ℕ → W.Val R) :
    digits W t L x * digits W t M y -
      send W (injectTop q t k sur md last zero)
        (convolution W q x y (keepTerms degree flag k (pairs L M))) =
      ((offTerms degree flag k (pairs L M)).map (scaled W t x y)).sum := by
  rw [ring_expand,sub_eq_iff_eq_add]
  funext i z
  rw [Pi.add_apply,Pi.add_apply,val_sum,val_sum]
  unfold send
  rw [reduce_total]
  let d := truncation (q i) (sur i) (md i) (last i) (zero i)
  let r := fun p => term W x y p i z
  have h := top_sum d ((keepTerms degree flag k (pairs L M)).map r)
  rw [List.map_map,List.map_map] at h
  exact (split_terms (zero i) degree flag (pairs L M) r).trans (congrArg
    (fun w => ((offTerms degree flag k (pairs L M)).map fun p => t i ^ degree p * r p).sum + w)
    h.symm)

end
end Erdos366.GateExpansion
