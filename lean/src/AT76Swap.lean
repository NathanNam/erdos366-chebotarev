import AS76End

namespace Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q D : α → Type} [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)] [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T D}
    {j : ∀ i, Q i → P i} {l : ∀ i, D i → Q i}
    {G : α → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x y : ∀ i, P i → G i} {I J : Sector} {h a : ℝ}

def port (Γ : Ctx T P) (x : ∀ i, P i → G i) : (canonical Γ).Val G :=
  fun i ω => x i (Internal.World.generic Γ i ω)

theorem reflect_tap {s : α → Plane} :
    (canonical Γ).AtSeq s (port Γ x) ↔ Γ.At s x := by
  exact Internal.World.supplies_tap.symm.trans
    ((Internal.World.generic_supplies (Γ := Γ) (x := x)).trans Ctx.supplies_tap)

theorem difference {R : Raw T G} (hx : Γ.Supplies R (x - y)) (e : Γ.Ext Δ j) :
    Δ.inc R (fun i => x i ∘ j i) = Δ.inc R (fun i => y i ∘ j i) := by
  have k : Δ.Supplies R ((fun i => x i ∘ j i) - (fun i => y i ∘ j i)) := hx.ext e
  simpa only [sub_add_cancel] using k.inc_add (fun i => y i ∘ j i)

theorem cool_tap (hx : (canonical Γ).At (up h) (port Γ x - port Γ y)) (ha : a ≤ h) :
    Γ.Supplies (Raw.tap (fun _ => up a)) (x-y) := by
  apply Ctx.supplies_tap.mpr
  apply reflect_tap.mp
  exact World.At.cool hx fun r => by simpa only [temp_up] using ha

/-- The two increments need not vanish. -/
theorem tap_price (hx : (canonical Γ).At (up h) (port Γ x - port Γ y)) (ha : a ≤ h) :
    Γ.inc (Raw.tap (fun _ => up a)) x = Γ.inc (Raw.tap (fun _ => up a)) y :=
  difference (cool_tap hx ha) Γ.ext_refl

end
end Erdos366.TapPrice
