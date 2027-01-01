import BG79Joint

namespace Erdos366.ReplaceGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.TapPrice Erdos366.GateExpansion
open Erdos366.BaseChange Erdos366.FreshGate Erdos366.GateHeat
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {P Q R : α → Type}
    [∀ i, Finite (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    [∀ i, Finite (R i)] [∀ i, Nonempty (R i)]
    {Γ : Ctx T P} {Δ : Ctx T Q} {Ξ : Ctx T R}
    {X Y G : α → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
    {x : ∀ i, P i → X i} {y : ∀ i, Q i → Y i} {w : ∀ i, R i → Y i}
    {I B J C : Sector} {a h : ℝ}

def Held (Γ : Ctx T P) (I : Sector) (a : Plane) (x : ∀ i, P i → X i) :=
  Γ.Typed I x ∧ Γ.At (fun _ => a) x

variable {a₀ : Plane}

omit [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] in
theorem Held.pull (e : Held Γ B a₀ x) {l : ∀ i, Q i → P i} (p : Γ.Ext Δ l) :
    Held Δ B a₀ (fun i u => x i (l i u)) := ⟨e.1.ext p,e.2.ext p⟩

omit [∀ i, Finite (X i)] in
theorem Held.minus {z : ∀ i, P i → X i} (e : Held Γ B a₀ x) (k : Held Γ B a₀ z) :
    Held Γ B a₀ (x-z) := by
  refine ⟨?_,(e.2.pair k.2).map (fun _ t => t.1-t.2)⟩
  filter_upwards [e.1,k.1] with i ei ki
  intro v w h
  exact congrArg₂ (· - ·) (ei h) (ki h)

theorem Held.has (e : Held Γ B a₀ x) :
    (canonical Γ).Has (Probe.tap a₀ : Probe T B X) (port Γ x) :=
  World.has_tap.mpr ⟨Internal.World.generic_typed (Γ := Γ) (x := x) e.1,
    Internal.World.generic_at (Γ := Γ) (x := x) e.2⟩

theorem Held.cost (e : Held Γ B a₀ x) (D : Probe T B X) :
    Γ.inc (raw D) x ≤ D.defect (Probe.tap a₀) := by
  let U : Probe T B X := Probe.tap a₀
  have u := (realize (p := U) e.1).mp e.has
  have le := Ctx.inc_le_defect (P := raw D) e.1 u
  unfold raw at le
  rw [Internal.Probe.mk_rep (L := T) (I := B) (X := X) D,
      Internal.Probe.mk_rep (L := T) (I := B) (X := X) U] at le
  exact le

def Propagates (B : Sector) (a₀ : Plane) (m : ∀ i, X i →+ Y i →+ G i)
    (D : Probe T C Y) (A : Probe T I G) :=
  ∀ (W : World T) (x : W.Val X) (y : W.Val Y),
    W.Has (Probe.tap a₀ : Probe T B X) x → W.Has (Probe.tap a₀ : Probe T C Y) y →
    W.Has D y → W.Has A (fun i p => m i (x i p) (y i p))

theorem deliver {m : ∀ i, X i →+ Y i →+ G i} {D : Probe T C Y} {A : Probe T I G}
    (e : Propagates B a₀ m D A) (hx : Held Γ B a₀ x) {z : ∀ i, P i → Y i}
    (hz : Held Γ C a₀ z) (sup : Γ.Supplies (raw D) z) :
    Γ.Supplies (raw A) (fun i p => m i (x i p) (z i p)) := by
  have k := e _ _ _ hx.has hz.has ((realize hz.1).mpr sup)
  exact (Internal.World.generic_supplies (Γ := Γ) (x := fun i p => m i (x i p) (z i p))).mp
    (Internal.World.has_iff.mp k).2

end
end Erdos366.ReplaceGate
