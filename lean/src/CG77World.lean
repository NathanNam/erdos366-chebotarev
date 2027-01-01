import CG77Chart
namespace Erdos366.PortGate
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
open Erdos366.ImageGate
open OAI.NumberTheory.Beal.ProbeCalculus.Internal.Saturation (Chart)
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
variable {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {β δ : Type} {t : Tree β δ} {I J : Sector} {h H : ℝ}
    {m : δ → ∀ i, G i →+ G i →+ G i} {z : β → ∀ i, P i → G i}
    {x : ∀ i, P i → G i}
/-- Evaluating the original ports in a chart above the root is pullback
along the one extension furnished by its transition. -/
theorem projection (Γ : Ctx T P) :
    ∀ᶠ c in chartsOf (canonical Γ), ∃ j : ∀ i, c.C i → P i,
      Γ.Ext (here (canonical Γ) c) j ∧
      ∀ {G : α → Type} (x : ∀ i, P i → G i),
        c.eval (port Γ x) = fun i => x i ∘ j i := by
  filter_upwards [Internal.World.eventually_root_le (Internal.World.ofCtx Γ)] with c hc
  obtain ⟨r⟩ := Internal.World.transition hc
  have e := r.ext_ctx (Internal.World.ofCtx Γ)
  rw [Internal.World.ctx_ofCtx] at e
  exact ⟨r.f,e,fun a => r.eval_lift a⟩

theorem of_matches {d : α → ℝ} (hd : Tendsto d (u : Filter α) atTop)
    (ht : Ordered I t) (hz : Stocks Γ z t) (hh : 0 ≤ h)
    (ty : Γ.Typed (rootSector t) x) (hm : Matches Γ I m z t h x)
    {Y : (canonical Γ).Val G}
    (run : Realizes (canonical Γ) I m (fun n => port Γ (z n)) t Y) :
    (canonical Γ).At (up h) (port Γ x - Y) := by
  let A := h * 3^depth t / 3
  obtain ⟨ap,fy⟩ := specialize_run ht (available hz) run A
  have tx : (canonical Γ).Typed (rootSector t) (port Γ x) := Internal.World.generic_typed ty
  have typeDiff := tx.sub fy.typed
  refine ⟨typeDiff.1,?_⟩
  filter_upwards [freeze_run ap,projection Γ] with c approx proj
  obtain ⟨j,e,eq⟩ := proj
  have leaf : (fun n => c.eval (port Γ (z n))) = pull z j := funext fun n => eq (z n)
  rw [leaf] at approx
  change (here (canonical Γ) c).At (fun _ => up h) (c.eval (port Γ x) - c.eval Y)
  rw [eq x]
  exact near_approx hd ht (stocks_pull hz e) hh (by unfold A; linarith)
    (matches_ext hm e) approx

end
end Erdos366.PortGate
