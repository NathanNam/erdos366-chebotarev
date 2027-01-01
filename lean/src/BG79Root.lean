import BG79Weight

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
variable {L : Sector} {U c : ℝ}

theorem anchored (T : Series u) (F : Type) [Field F] [Finite F]
    (fit : Fits d J g) (sym : J.lo = -J.hi) (hc : 0 ≤ c) (n : ℕ) :
    Move T F d c J.mass g.all g.left g.right J n := by
  refine ⟨J,g,fit,sym,rfl,le_rfl,?_⟩
  intro h hh
  have hq : 0 ≤ Real.log (Nat.card F) := Real.log_nonneg (by exact_mod_cast Finite.one_lt_card.le)
  apply le_add_of_nonneg_right
  rw [← map_zero (Asymptotic.const u),Asymptotic.const_le]
  have := J.mass_pos
  positivity

/-- For the actual root, only moves below it remain. -/
theorem compare_root (s : Segre.Saturated T) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (fit : Fits d J g) (sym : J.lo = -J.hi) (sh : Shares g.left g.right J)
    {l : Layout g.all g.left n} {r : Layout g.all g.right n}
    (el : moves T F d c J.mass l) (er : moves T F d c J.mass r)
    {z : Input T F J (2*n)} (b : Built T F (.fork J fit.inside sh l r) z) (hh : 0 ≤ h) :
    0 ≤ deficitAt z h ∧ deficitAt z h ≤ Asymptotic.const u
      ((1+3*weight l+3*weight r)*allowance d c J.mass (Real.log (Nat.card F)) h (2*n)) := by
  refine ⟨gap_nonneg z.floor hh,(accumulate b hh).trans ?_⟩
  have m : moves T F d c J.mass (.fork J fit.inside sh l r) := by
    rw [moves]
    exact ⟨anchored T F fit sym hc n,el,er⟩
  have e := weighted_sum s hd hc J.mass_pos.le _ m hh
  rw [weight] at e
  exact e

end
end Erdos366.ReplaceGate
