import BC78Layer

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
variable [∀ i, Finite (R i)] [∀ i, Finite (F i)]
    {q : ∀ i, R i →+* F i} {z : W.Val R} {z' : W.Val F}

/-- Transfer one ring and one convolution reading using only the masked
discarded products on J. There are no selected fragments for these products. -/
theorem masked_transfer (j : J ≤ I)
    (sur : ∀ i, Function.Surjective (q i)) (md : ∀ i a, q i a = 0 ↔ t i ∣ a)
    (last : ∀ i, t i ^ k ≠ 0) (zero : ∀ i, t i ^ (k+1) = 0)
    (whole : Fragment W I J (digits W t L x * digits W t M y) z)
    (coefficient : Fragment W I J
      (convolution W q x y (keepTerms degree flag k (pairs L M))) z')
    (supply : ∀ p ∈ offTerms degree flag k (pairs L M), Masked W I J H (scaled W t x y p)) :
    W.At (up H) (z - send W (injectTop q t k sur md last zero) z') := by
  refine transfer j whole (map_fragment j (injectTop q t k sur md last zero) coefficient) ?_
  rw [layer_split sur md last zero]
  exact mask_sum j _ _ supply

end
end Erdos366.GateExpansion
