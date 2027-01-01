import BH79Tree
import BH79Loss

namespace Erdos366.SiteGate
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
open Erdos366.TapPrice Erdos366.GateExpansion Erdos366.BaseChange
open Erdos366.FreshGate Erdos366.ReplaceGate
open Erdos366.Nested (Shares)
variable {α : Type} {u : Ultrafilter α} {T : Series u}
    {F : Type} [Field F] [Finite F] {n : ℕ}
    {g : Angle} {d h : ℝ} {I B C J : Sector}

variable {R q : ℝ}

theorem amount_child (s : Scale R d) (hq : 0 ≤ q) (hh : 0 ≤ h) (n : ℕ) :
    amount R d q (3*h) n ≤ 3*amount R d q h (2*n) := by
  have p := s.widths.1
  have m : 0 ≤ error R d := by unfold error; linarith [s.pos,s.bounds.2.2.2]
  have le : (n:ℝ) ≤ ((2*n:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*n by omega)
  unfold amount
  rw [show 3*h*halfWidth d*q = 3*(h*halfWidth d*q) by ring,← mul_assoc 3 (h*halfWidth d*q)]
  gcongr

theorem weight_depth (t : Layout ambient J n) :
    weight t ≤ (7:ℝ)^depth (plan t) := by
  induction t with
  | leaf => simp [weight,plan,depth]
  | fork J j g l r ih ik =>
    let m := max (depth (plan l)) (depth (plan r))
    have a : weight l ≤ (7:ℝ)^m := ih.trans (pow_le_pow_right₀ (by norm_num) (le_max_left ..))
    have b : weight r ≤ (7:ℝ)^m := ik.trans (pow_le_pow_right₀ (by norm_num) (le_max_right ..))
    have p : 1 ≤ (7:ℝ)^m := one_le_pow₀ (by norm_num)
    rw [weight,plan,depth,pow_succ]
    unfold m at *
    linarith

theorem amount_nn (s : Scale R d) (hq : 0 ≤ q) (hh : 0 ≤ h) (n : ℕ) :
    0 ≤ amount R d q h n := by
  have p := s.widths.1
  have m : 0 ≤ error R d := by unfold error; linarith [s.pos,s.bounds.2.2.2]
  unfold amount
  positivity


end
end Erdos366.SiteGate
