import BG79Port
import BG79Fresh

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

/-- Spectral 9460–9475. Only the two contexts must be independent. -/
theorem recurrence (l : B ≤ I) (r : C ≤ I) (j : J ≤ I) (g : Shares B C J)
    {x : Input T F B n} {y : Input T F C n} {z : Input T F J (2*n)}
    (e : Joined I x y z) (hh : 0 ≤ h) :
    deficitAt z h ≤ loss T F I B C J n h + deficitAt x (3*h) + deficitAt y (3*h) := by
  rw [raw_gap l r j e]
  exact two_inputs g l r j (fun _ => convolution n F) hh x.floor y.floor
    (factor_floor T B n F) (factor_floor T C n F)

theorem local_gate (s : Segre.Saturated T) (fit : Fits d J g)
    (e : Shares g.left g.right J)
    {x : Input T F g.left n} {y : Input T F g.right n} {z : Input T F J (2*n)}
    (f : Joined g.all x y z) (hh : 0 ≤ h) :
    0 ≤ deficitAt z h ∧
    deficitAt z h ≤ Asymptotic.const u
        (h*J.mass*Real.log (Nat.card F)*(Real.sqrt (2*(n:ℝ))+72*d*(2*(n:ℝ)))) +
          deficitAt x (3*h) + deficitAt y (3*h) :=
  ⟨gap_nonneg z.floor hh, (recurrence g.left_le g.right_le fit.inside e f hh).trans
    (add_le_add (add_le_add (known s fit F n hh) le_rfl) le_rfl)⟩

end
end Erdos366.ReplaceGate
