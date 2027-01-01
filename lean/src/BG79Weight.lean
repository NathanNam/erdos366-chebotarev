import BG79Move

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

def moves (T : Series u) (F : Type) [Field F] [Finite F] (d c U : ℝ) :
    {B : Sector} → {n : ℕ} → Layout I B n → Prop
  | _,_, .leaf .. => True
  | _,_, .fork (B := V) (C := W) (n := m) J _ _ l r =>
      Move T F d c U I V W J m ∧ moves T F d c U l ∧ moves T F d c U r

def weight : {B : Sector} → {n : ℕ} → Layout I B n → ℝ
  | _,_, .leaf .. => 0
  | _,_, .fork _ _ _ l r => 1+3*weight l+3*weight r

theorem weight_pos (t : Layout I B n) : 0 ≤ weight t := by
  induction t with
  | leaf => rw [weight]
  | fork _ _ _ _ _ a b => rw [weight]; positivity

theorem smaller {q : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hu : 0 ≤ U) (hq : 0 ≤ q)
    (hh : 0 ≤ h) (n : ℕ) :
    allowance d c U q (3*h) n ≤ 3*allowance d c U q h (2*n) := by
  have le : (n:ℝ) ≤ ((2*n:ℕ):ℝ) := by exact_mod_cast (show n ≤ 2*n by omega)
  unfold allowance
  rw [show 3*h*U*q = 3*(h*U*q) by ring,← mul_assoc 3 (h*U*q)]
  gcongr

theorem weighted_sum (s : Segre.Saturated T) (hd : 0 ≤ d) (hc : 0 ≤ c) (hu : 0 ≤ U)
    (t : Layout I B n) (e : moves T F d c U t) (hh : 0 ≤ h) :
    total T F t h ≤ Asymptotic.const u (weight t * allowance d c U (Real.log (Nat.card F)) h n) := by
  induction t generalizing h with
  | leaf => simp only [total,weight,zero_mul,map_zero,le_refl]
  | @fork B C n J j g l r ih ik =>
    rw [moves] at e
    have p : 0 ≤ 3*h := by positivity
    have hq : 0 ≤ Real.log (Nat.card F) := Real.log_nonneg (by exact_mod_cast Finite.one_lt_card.le)
    have small := smaller hd hc hu hq hh n
    rw [total,weight]
    apply (add_le_add (add_le_add (move_bound s hd e.1 hh) (ih e.2.1 p)) (ik e.2.2 p)).trans
    rw [← map_add,← map_add,Asymptotic.const_le]
    linarith only [mul_le_mul_of_nonneg_left small (weight_pos l),
      mul_le_mul_of_nonneg_left small (weight_pos r)]

end
end Erdos366.ReplaceGate
