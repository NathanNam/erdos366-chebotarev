import BC78Ring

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

/-- The two input lists retain their order and multiplicities. -/
def convolution (W : World T) (q : ∀ i, R i →+* F i)
    (x y : ℕ → W.Val R) (U : List (ℕ × ℕ)) : W.Val F :=
  (U.map fun p => (send W (fun i => (q i).toAddMonoidHom) (x p.1)) *
                  (send W (fun i => (q i).toAddMonoidHom) (y p.2))).sum

variable [∀ i, Finite (F i)]

theorem field_coefficient (j : J ≤ I) (q : ∀ i, R i →+* F i)
    (x y : ℕ → W.Val R) (U : List (ℕ × ℕ)) (v : ℕ × ℕ → W.Val F)
    (parts : ∀ p ∈ U, Fragment W I J
      ((send W (fun i => (q i).toAddMonoidHom) (x p.1)) *
       (send W (fun i => (q i).toAddMonoidHom) (y p.2))) (v p)) :
    Fragment W I J (convolution W q x y U) (U.map v).sum :=
  fragment_sum j _ _ _ parts

omit [∀ i, Finite (F i)] in
theorem reduce_total (q : ∀ i, R i →+* F i) (x y : ℕ → W.Val R) (U : List (ℕ × ℕ))
    (i : α) (z : W.Ω) :
    convolution W q x y U i z = (U.map fun p => q i (term W x y p i z)).sum := by
  unfold convolution
  rw [val_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  exact (map_mul (q i) _ _).symm

end
end Erdos366.GateExpansion
