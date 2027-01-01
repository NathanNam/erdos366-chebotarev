import BG79Step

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

/-- A tap as a probe and an ordinary attachment have the same increment
on every port typed on the interval. -/
theorem ordinary (hx : Γ.Typed B x) (p : Plane) :
    Γ.inc (raw (Probe.tap p : Probe T B X)) x = Γ.inc (Raw.tap (fun _ => p)) x := by
  let A := raw (Probe.tap p : Probe T B X)
  let D : Raw T X := Raw.tap (fun _ => p)
  have l := Γ.att_ext A x
  have r := Γ.att_ext D x
  have e := (realize (p := Probe.tap p) (hx.ext l)).mpr (Γ.supplies_att A x)
  have s := (Ctx.supplies_tap.mpr (reflect_tap.mp (World.has_tap.mp e).2)).inc
  have t := ((realize (p := Probe.tap p) (hx.ext r)).mp (World.has_tap.mpr
    ⟨Internal.World.generic_typed (Γ := Γ.att D x) (x := fun i t => x i t.1) (hx.ext r),
    reflect_tap.mpr (Ctx.supplies_tap.mp (Γ.supplies_att D x))⟩)).inc
  exact (add_zero _).symm.trans ((congrArg (_ + ·) s.symm).trans
    ((Γ.inc_swap A D x x).trans ((congrArg (_ + ·) t).trans (add_zero _))))

def volume (T : Series u) (I : Sector) (X : α → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] (h : ℝ) : Asymptotic u :=
  (Probe.tap (up h) : Probe T I X).len

def charge (Γ : Ctx T P) (x : ∀ i, P i → X i) (h : ℝ) : Asymptotic u :=
  Γ.inc (Raw.tap (fun _ => up h)) x

def gap (Γ : Ctx T P) (B : Sector) (x : ∀ i, P i → X i) (h : ℝ) :=
  volume T B X h - charge Γ x h

theorem tariff (T : Series u) (B : Sector) (X : α → Type) [∀ i, Finite (X i)]
    [∀ i, AddCommGroup (X i)] (hh : 0 ≤ h) :
    (Probe.tap (up h) : Probe T B X).defect (Probe.tap 0) = volume T B X h := by
  rw [Probe.defect_of_ge (Probe.tap_mono (by intro _ _; simpa using hh)),Probe.len_tap_zero, sub_zero]
  rfl

theorem gap_nonneg (hx : Floor Γ B x) (hh : 0 ≤ h) : 0 ≤ gap Γ B x h := by
  have a : Held Γ B 0 x := hx
  have le := a.cost (Probe.tap (up h))
  rw [ordinary hx.1, tariff T B X hh] at le
  exact sub_nonneg.mpr le

end
end Erdos366.ReplaceGate
