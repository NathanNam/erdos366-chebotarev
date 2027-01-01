import BG79Supply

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

def rate (Γ : Ctx T P) (Δ : Ctx T Q) (A : Probe T I G)
    (m : ∀ i, X i →+ Y i →+ G i) (x : ∀ i, P i → X i) (y : ∀ i, Q i → Y i) :=
  (Γ.prod Δ).inc (raw A) (fun i t => m i (x i t.1) (y i t.2))

variable {a₀ : Plane} {m : ∀ i, X i →+ Y i →+ G i} {D : Probe T C Y} {A : Probe T I G}

/-- One input replacement with a general input probe and general raw output
probe. The replacement input needs only a floor in a separate context. -/
theorem replace_one (e : Propagates B a₀ m D A) (hx : Held Γ B a₀ x)
    (hy : Held Δ C a₀ y) (hw : Held Ξ C a₀ w) :
    rate Γ Ξ A m x w + Δ.inc (raw D) y ≤ rate Γ Δ A m x y + D.defect (Probe.tap a₀) := by
  let U := Δ.prod (Γ.prod Ξ)
  let v (i) (t : P i × R i) := m i (x i t.1) (w i t.2)
  let z (i) (t : Q i × P i × R i) := m i (x i t.2.1) (y i t.1)
  let d (i) (t : Q i × P i × R i) := y i t.1 - w i t.2.2
  have hp := Δ.prod_ext_right (Γ.prod Ξ)
  have hu : Held U B a₀ (fun i t => x i t.2.1) := hx.pull ((Γ.prod_ext_left Ξ).trans hp)
  have hd : Held U C a₀ d := (hy.pull (Δ.prod_ext_left _)).minus (hw.pull ((Γ.prod_ext_right Ξ).trans hp))
  have left := (hd.pull (U.att_ext (raw A) z)).cost D
  have r := U.att_ext (raw D) d
  have hg := deliver e (hu.pull r) (hd.pull r) (U.supplies_att (raw D) d)
  have he : (fun i t => m i (x i t.1.2.1) (d i t.1) :
      ∀ i, (Q i × P i × R i) × (raw D).Y i → G i) =
      ((fun i t => z i t.1) - (fun i t => v i t.1.2)) := by
    funext i t
    exact map_sub (m i (x i t.1.2.1)) _ _
  change (U.att (raw D) d).Supplies (raw A) (fun i t => m i (x i t.1.2.1) (d i t.1)) at hg
  rw [he] at hg
  have r₀ := switch Δ (Γ.prod Ξ) (raw D) (raw A) y (fun i t => w i t.2) z v _ left hg
  have end_price : U.inc (raw A) z = rate Γ Δ A m x y :=
    first_two Γ Δ Ξ (raw A) (fun i t => m i (x i t.1) (y i t.2))
  exact r₀.trans_eq (congrArg (· + _) end_price)

end
end Erdos366.ReplaceGate
