import CF76Code
namespace Erdos366.DualGate
open Erdos366.OmitGate
open Erdos366.MixedGate
open Erdos366.Projection Erdos366.RegisterGate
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
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.RawPacket Erdos366.LeafScale Erdos366.ShadowAngles Erdos366.ShadowGate
open Erdos366.ShadowField Erdos366.ShadowProduct Erdos366.FiniteShadow Erdos366.MomentProof
open Erdos366.BillGate
set_option maxRecDepth 7000
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
variable {Λ X : Type} [AddCommGroup X] {A : Λ → α → Type} [∀ l i, AddCommGroup (A l i)]
    {Y : α → Type} {h : ℝ}

/-- A tap can have different targets in different fibres. -/
def plusTap (Δ : Ctx T Q) (a : ℝ) {U : α → Type} (x : ∀ i, Q i → U i) :=
  Δ.more (fun i => Body.tap (T.lab i) (up a) (x i))

theorem tap_iso (Δ : Ctx T Q) (a : ℝ) {U : α → Type} [∀ i, Finite (U i)]
    [∀ i, AddCommGroup (U i)] (x : ∀ i, Q i → U i) :
    (plusTap Δ a x).Iso (Δ.att (Raw.tap (fun _ => up a)) x)
      (fun _ => Equiv.prodPUnit _) := by
  refine ⟨.of_forall fun _ _ _ _ => ⟨And.left,fun h => ⟨h,Env.rel_refl⟩⟩,
    .of_forall fun _ => ?_⟩
  simp only [plusTap,Ctx.att_b,Ctx.more_b,Raw.tap,Raw.ofBody,Body.comap_add,
    Body.comap_tap]
  rfl

/-- Direct price increments for old requests and taps. No finite replacement
or attachment variables occur in the definition of a new output charge. -/
def billOf (T : Series u) (g : ∀ l i, X →+ A l i) (a : Λ → ℝ) :
    List (Request T P ⊕ Λ) →
    ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)],
      Ctx T Q → (∀ i, Q i → P i) → (∀ i, Q i → X) → Asymptotic u
  | [], _, _, _, _, _, _ => 0
  | .inl b :: q, _, _, _, Δ, j, x =>
    Δ.inc b.probe (fun i => b.port i ∘ j i) +
    billOf T g a q (Δ.att b.probe (fun i => b.port i ∘ j i))
      (fun i => j i ∘ Prod.fst) (fun i => x i ∘ Prod.fst)
  | .inr l :: q, _, _, _, Δ, j, x =>
    let Δ' := plusTap Δ (a l) (U := A l) (fun i => g l i ∘ x i)
    Δ'.price - Δ.price + billOf T g a q Δ' j x

end
end Erdos366.DualGate
