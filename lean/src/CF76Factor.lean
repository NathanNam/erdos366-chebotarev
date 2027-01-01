import CF76Tuple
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
variable {α κ ρ Λ : Type} [Fintype ρ] [Finite Λ] {R ι : κ → Type}
    [∀ a, Ring (R a)] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    {A : Λ → α → Type} [∀ l i, AddCommGroup (A l i)]

/-- Choose one finite ring per original packet and site. These serve the
entire family simultaneously, including repeated positions of σ. -/
theorem factor (basis : ∀ a, Vec (ι a) ≃+ R a) (σ : ρ → κ)
    (g : ∀ l i, (∀ b, R (σ b)) →+ A l i) (ok : ∀ l i, Admits (A l i))
    {Y : α → Type} [∀ i, Finite (Y i)] (v : ∀ i, Y i → ∀ b, R (σ b)) :
    ∃ (F : κ → α → Type) (_ : ∀ a i, Finite (F a i)) (_ : ∀ a i, Ring (F a i))
      (φ : ∀ a i, R a →+* F a i)
      (B : Λ → α → Type) (_ : ∀ l i, Finite (B l i)) (_ : ∀ l i, AddCommGroup (B l i))
      (w : ∀ l i, (∀ b, F (σ b) i) →+ B l i),
      ∀ l i c d, g l i (v i c) = g l i (v i d) ↔
        w l i (fun b => φ (σ b) i (v i c b)) = w l i (fun b => φ (σ b) i (v i d b)) := by
  let C := fun l i => Classical.choice (code_exists (ok l i) (g l i ∘ v i))
  let B := fun l i => (C l i).B
  let H := fun i => ∀ l, B l i
  let f : ∀ i, (∀ b, R (σ b)) →+ H i := fun i =>
    AddMonoidHom.mk' (fun x l => (C l i).e (g l i x)) (by
      intro x y
      funext l
      exact map_add ((C l i).e.comp (g l i)) x y)
  let π : ∀ l i, H i →+ B l i := fun l _ =>
    AddMonoidHom.mk' (fun x => x l) (by intros; rfl)
  let d := fun i => collect (R := fun b => R (σ b)) (f i)
  refine ⟨fun a i => Panel (R a) (H i),fun a i => panel_finite (basis a),
    fun a i => inferInstanceAs (Ring (Panel (R a) (H i))),fun a i => act (R a) (H i),
    B, fun l i => (C l i).fin,fun l i => (C l i).grp,fun l i => (π l i).comp (d i),?_⟩
  intro l i c c'
  dsimp only [AddMonoidHom.comp_apply,d]
  rw [collect_act,collect_act]
  exact ⟨fun h => congrArg (C l i).e h,(C l i).sep c c'⟩

end
end Erdos366.DualGate
