import CG77Descent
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
variable {W : World T}
    {X : β → W.Val G} {Y : W.Val G}
def chartsOf (W : World T) := Internal.World.charts W

def here (W : World T) (c : Chart T) := Internal.World.ctx W c

/-- A single world assertion eventually gives a persistent assertion
about the evaluated chart port. -/
theorem freeze_has {p : Probe T J G} (a : W.Has p Y) :
    ∀ᶠ c in chartsOf W, ∀ {Q : α → Type} [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
      {Δ : Ctx T Q} {j : ∀ i, Q i → c.C i}, (here W c).Ext Δ j →
      (canonical Δ).Has p (port Δ (fun i => c.eval Y i ∘ j i)) := by
  have f := Internal.World.has_iff.mp a
  filter_upwards [f.1.2,f.2.2] with c ty su
  intro Q _ _ Δ j e
  exact (Erdos366.FreshGate.realize (p := p) (ty.ext e)).mpr (su.ext e)

theorem freeze_run (a : Approx W I m X H t Y) :
    ∀ᶠ c in chartsOf W, PersistentApprox (here W c) I m
      (fun n => c.eval (X n)) H t (c.eval Y) := by
  induction t generalizing Y with
  | leaf B n =>
    change Y = X n at a
    subst Y
    exact .of_forall fun _ _ _ _ _ _ _ => rfl
  | node J r l k il ik =>
    obtain ⟨a,b,al,br,ta,tb⟩ := a
    filter_upwards [il al,ik br,freeze_has ta,freeze_has tb] with c pl pr h₁ h₂
    intro Q _ _ Δ j e
    exact ⟨port Δ (fun i => c.eval a i ∘ j i),port Δ (fun i => c.eval b i ∘ j i),
      pl e,pr e,h₁ e,h₂ e⟩

end
end Erdos366.PortGate
