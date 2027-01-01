import CS11Install
namespace Erdos366.PacketFamily
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7200
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open OAI.NumberTheory.Transcendence.Tensor
open Erdos366.MixedGate Erdos366.FixedTaps WindowPrice
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.ReadingGate Erdos366.JointCost
open Erdos366.TapPrice Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.DualGate
open Erdos366.LeafScale Erdos366.ShadowGate Erdos366.RemovalGate

open Erdos366.TwoCuts
open Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.Nested Erdos366.CascadeGate Erdos366.QuotientTerm Erdos366.BaseChange

open Erdos366.DigitPrice

variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {X D Y Z : Type} [Finite X] [Nonempty X] [Finite D] [Nonempty D]
    [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
    {A : Env X} {C : Env D} {B : Env Y} {B' : Env Z}
    {j : Y → X} {k : Z → X × D} {b : Family Y} {b' : Family Z}

theorem base_prod (L : ScaledModel v κ) (A : Env X) (C : Env D) :
    (Ctx.base L.series (fun _ => A)).prod (Ctx.base L.series (fun _ => C)) =
    Ctx.base L.series (fun _ => A.prod C) := by
  apply Ctx.ext
  · rfl
  funext i
  simp only [Ctx.prod_b,Ctx.base_b,Body.comap_tap,Function.id_comp]
  change _ = tap _ 0 (fun w : X × D => (w.1,w.2))
  rw [tap_pair]

/-- A join records both original endpoints. Only the common context
and its two projections are allowed to vary with the model. -/
def Joined (L : ScaledModel v κ) (C : Env D) (B : Env Y) (B' : Env Z)
    (j : Y → X) (k : Z → X × D) (b : Family Y) (b' : Family Z)
    (a a' : Asymptotic L.U) : Prop :=
  ∃ (W : L.ι → Type) (_ : ∀ i, Finite (W i)) (_ : ∀ i, Nonempty (W i))
    (Ω : Ctx L.series W) (r : ∀ i, W i → Y × D) (w : ∀ i, W i → Z),
    Chain ((actual L B b).prod (Ctx.base L.series (fun _ => C))) Ω r a' ∧
    Chain (actual L B' b') Ω w a ∧
    ∀ᶠ i in L.U, FibreSquare (B.prod C) B' (Ω.A i) (Prod.map j id) k (r i) (w i)

theorem join_fixed (L : ScaledModel v κ) {a a' : Asymptotic L.U}
    (p : Replay (Ctx.base L.series (fun _ => A)) (actual L B b) (fun _ => j) a)
    (q : Replay (Ctx.base L.series (fun _ => A.prod C)) (actual L B' b') (fun _ => k) a') :
    Joined L C B B' j k b b' a a' := by
  rw [← base_prod L A C] at q
  exact join_replays (independent_replay p (Ctx.base L.series (fun _ => C))) q

end
end Erdos366.PacketFamily
