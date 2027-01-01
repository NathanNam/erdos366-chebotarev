import AY78Aligned


namespace Erdos366.SharedEval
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

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ Δ Ξ : Ctx T P} {Λ : Ctx T Q} {Ω : Ctx T D}
    {t : ℝ}

theorem same_fee {Γ' Δ' Ξ' : Ctx T Q} {l : ∀ i, Q i → P i} {b : Asymptotic u}
    (a : FreePath Γ Γ' l b) (c : FreePath Δ Δ' l b) (d : FreePath Ξ Ξ' l b)
    (hp : Ξ.price = (1-t) • Γ.price + t • Δ.price) :
    Ξ'.price = (1-t) • Γ'.price + t • Δ'.price := by
  rw [sub_eq_iff_eq_add.mp (balance d),sub_eq_iff_eq_add.mp (balance a),
    sub_eq_iff_eq_add.mp (balance c),hp,smul_add,smul_add,add_add_add_comm,
    ← add_smul,sub_add_cancel,one_smul]

theorem unbill {x y w : Asymptotic u}
    (hp : Ξ.price = (1-t) • Γ.price + t • Δ.price)
    (hs : Ξ.price + w ≤ (1-t) • (Γ.price + x) + t • (Δ.price + y)) :
    w ≤ (1-t) • x + t • y := by
  rw [hp,smul_add,smul_add,add_add_add_comm ((1-t) • Γ.price) ((1-t) • x)] at hs
  exact le_of_add_le_add_left hs

end
end Erdos366.SharedEval
