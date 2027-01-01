import AT76Ring
import AR76Natural

namespace Erdos366.Projection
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

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {G : α → Type} [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}

/-- The bound is on the target probe at this sector. The homomorphism
need not be onto, and its fibres may depend on the site. -/
structure Test (T : Series u) (G : α → Type) [∀ i, AddCommGroup (G i)]
    (J : Sector) (h : ℝ) where
  F : α → Type
  [fin : ∀ i, Finite (F i)]
  [grp : ∀ i, AddCommGroup (F i)]
  ψ : ∀ i, G i →+ F i
  probe : Raw T F
  bound : Internal.Probe.mk J probe ≤ (Probe.tap (up h) : Probe T J F)

attribute [instance] Test.fin Test.grp

def point (a : Test T G J h) (x : ∀ i, P i → G i) : Request T P :=
  ⟨a.F, a.probe, fun i => a.ψ i ∘ x i⟩

theorem project_supplies (a : Test T G J h) (tx : Γ.Typed J x) (ty : Γ.Typed J y)
    (hx : (canonical Γ).At (up h) (port Γ x - port Γ y)) :
    Γ.Supplies a.probe ((fun i => a.ψ i ∘ x i) - (fun i => a.ψ i ∘ y i)) := by
  have tx' : (canonical Γ).Typed J (port Γ x) := Internal.World.generic_typed tx
  have ty' : (canonical Γ).Typed J (port Γ y) := Internal.World.generic_typed ty
  have p : (canonical Γ).Has (Probe.tap (up h) : Probe T J a.F)
      (send (canonical Γ) a.ψ (port Γ x - port Γ y)) :=
    World.has_tap.mpr ⟨(tx'.sub ty').map (fun i => a.ψ i),hx.map (fun i => a.ψ i)⟩
  have e : send (canonical Γ) a.ψ (port Γ x - port Γ y) =
      port Γ ((fun i => a.ψ i ∘ x i) - (fun i => a.ψ i ∘ y i)) := by
    funext i ω
    exact map_sub (a.ψ i) _ _
  rw [e] at p
  exact Internal.World.generic_supplies.mp
    (Internal.World.has_mk.mp (Internal.World.Has.mono p a.bound)).2

theorem project_price (a : Test T G J h) (tx : Γ.Typed J x) (ty : Γ.Typed J y)
    (hx : (canonical Γ).At (up h) (port Γ x - port Γ y)) :
    EqualPrice Γ (point a x) (point a y) := by
  intro Q _ _ Δ j e
  exact difference (project_supplies a tx ty hx) e

def tapTest {F : α → Type} [∀ i, Finite (F i)] [∀ i, AddCommGroup (F i)]
    (T : Series u) (J : Sector) (ψ : ∀ i, G i →+ F i) (ha : a ≤ h) : Test T G J h :=
  ⟨F,ψ,Raw.tap (fun _ => up a),Probe.tap_mono (fun r _ => by simpa only [temp_up] using ha)⟩

end
end Erdos366.Projection
