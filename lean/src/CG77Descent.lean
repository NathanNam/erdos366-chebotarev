import CF76Final
import CC77Finish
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
/-- Supply of a pulled original port reflects back across all free steps. -/
theorem descend {b : Asymptotic u} (p : FreePath Γ Δ j b) (B : Raw T G) (x : ∀ i, P i → G i) :
    Δ.Supplies B (fun i => x i ∘ j i) ↔ Γ.Supplies B x := by
  induction p with
  | start => rfl
  | @push Q K _ _ _ _ Ξ l c R v prev ok ih =>
    exact (ok.att (Q := B) (y := fun i => x i ∘ l i)).trans ih

/-- An approximation in every extension of the starting context. -/
def PersistentApprox (Γ : Ctx T P) (I : Sector) (m : δ → ∀ i, G i →+ G i →+ G i)
    (z : β → ∀ i, P i → G i) (H : ℝ) (t : Tree β δ) (x : ∀ i, P i → G i) : Prop :=
  ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Δ : Ctx T Q} {j : ∀ i, Q i → P i}, Γ.Ext Δ j →
    Approx (canonical Δ) I m (fun n => port Δ (pull z j n)) H t (port Δ (fun i => x i ∘ j i))

/-- Compare against just one free evaluation and descend. -/
theorem near_approx {y : ∀ i, P i → G i} {d : α → ℝ}
    (hd : Tendsto d (u : Filter α) atTop) (ht : Ordered I t) (hz : Stocks Γ z t)
    (hh : 0 ≤ h) (bound : h * 3^depth t ≤ 3*H)
    (hm : Matches Γ I m z t h x) (ap : PersistentApprox Γ I m z H t y) :
    Γ.At (fun _ => up h) (x-y) := by
  obtain ⟨Q,fq,nq,Δ,j,b,v,p,st⟩ := evaluate hd ht hz m
  have e := extends_free p
  have a := hm e v st
  have c := Erdos366.QuotientTerm.shadow ht (available (stocks_pull hz e))
    (ap e) (st.2 Δ.ext_refl) hh bound
  change (canonical Δ).At (up h) (port Δ (fun i => y i ∘ j i) - port Δ v) at c
  have r := a.sub c
  rw [sub_sub_sub_cancel_right] at r
  apply Ctx.supplies_tap.mp
  exact (descend p _ (x-y)).mp (cool_tap r le_rfl)

end
end Erdos366.PortGate
