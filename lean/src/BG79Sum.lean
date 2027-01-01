import BG79Tree
import BG79Recur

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
open Erdos366.Nested (Shares)
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {F : Type} [Field F] [Finite F] {n : ℕ}
    {g : Angle} {d h : ℝ} {I B C J : Sector}

/-- The only prices on the right are those of separate, independent
coefficient arrays at a single node, in the common frame. -/
def total (T : Series u) (F : Type) [Field F] [Finite F] :
    {B : Sector} → {n : ℕ} → Layout I B n → ℝ → Asymptotic u
  | _,_, .leaf .., _ => 0
  | _,_, .fork (B := U) (C := V) (n := m) J _ _ l r, t =>
      loss T F I U V J m t + total T F l (3*t) + total T F r (3*t)

theorem accumulate {t : Layout I B n} {z : Input T F B n} (b : Built T F t z)
    (hh : 0 ≤ h) : deficitAt z h ≤ total T F t h := by
  induction b generalizing h with
  | leaf D k e =>
    rw [total]
    exact (atom_zero T F D k hh).le
  | @fork B C J n j g l r x y z a b f ih ik =>
    rw [total]
    have hp : 0 ≤ 3*h := by positivity
    exact (recurrence (inside l) (inside r) j g f hh).trans
      (add_le_add (add_le_add le_rfl (ih hp)) (ik hp))

theorem tree_bound (T : Series u) (F : Type) [Field F] [Finite F]
    {co : α → ℝ} (hc : Tendsto co (u : Filter α) atTop) (t : Layout I B n) :
    (∃ z, Built T F t z) ∧
    ∀ z, Built T F t z → ∀ h : ℝ, 0 ≤ h →
      0 ≤ deficitAt z h ∧ deficitAt z h ≤ total T F t h :=
  ⟨construct T F hc t,fun z k _ hh => ⟨gap_nonneg z.floor hh,accumulate k hh⟩⟩

end
end Erdos366.ReplaceGate
