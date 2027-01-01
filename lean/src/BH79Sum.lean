import BH79Place
import BH79Weight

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

theorem combined (sat : Segre.Saturated T) (s : Scale R d) (F : Type) [Field F] [Finite F]
    (t : Layout ambient J n) (a : Directed d t) (p : Facing d (pivot J) J)
    (e : |pivot J|+space d (plan t) ≤ R*d) (hh : 0 ≤ h) :
    total T F t h ≤ Asymptotic.const u (weight t * amount R d (Real.log (Nat.card F)) h n) := by
  induction t generalizing h with
  | leaf => simp only [total,weight,zero_mul,map_zero,le_refl]
  | @fork B C n J j g l r ih ik =>
    rw [Directed] at a
    rw [plan] at e
    obtain ⟨b,⟨fl,el⟩,fr,er⟩ := descend s p (plan l) (plan r) e a.1 a.2.1
    have h3 : 0 ≤ 3*h := by positivity
    have hq : 0 ≤ Real.log (Nat.card F) := Real.log_nonneg (by exact_mod_cast Finite.one_lt_card.le)
    have small := amount_child s hq hh n
    rw [total,weight]
    apply (add_le_add (add_le_add (gate_loss sat s b F n hh)
      (ih a.2.2.1 fl el h3)) (ik a.2.2.2 fr er h3)).trans
    rw [← map_add,← map_add,Asymptotic.const_le]
    linarith only [mul_le_mul_of_nonneg_left small (weight_pos l),
      mul_le_mul_of_nonneg_left small (weight_pos r)]

theorem root_room (s : Scale R d) (A : Plan n) (e : 2*(depth A:ℝ) ≤ R) :
    |pivot (origin s)| + space d A ≤ R*d := by
  rw [(start s).2.1,abs_zero,zero_add]
  exact mul_le_mul_of_nonneg_right e s.pos.le

theorem realize (s : Scale R d) (A : Plan n) (e : 2*(depth A:ℝ) ≤ R) :
    ∃ t : Layout ambient (origin s) n, plan t = A ∧ Directed d t :=
  place s A (start s).1 (start s).2.2 (root_room s A e)

theorem realized_price (sat : Segre.Saturated T) (s : Scale R d)
    {t : Layout ambient (origin s) n} (a : Directed d t) (e : 2*(depth (plan t):ℝ) ≤ R)
    {z : Input T F (origin s) n} (b : Built T F t z) (hh : 0 ≤ h) :
    ∃ v : ℝ, charge z.ctx z.val h = Asymptotic.const u v ∧
      0 ≤ h*(origin s).mass*Real.log (Nat.card F)*n-v ∧
      h*(origin s).mass*Real.log (Nat.card F)*n-v ≤
        factorSum (plan t) * amount R d (Real.log (Nat.card F)) h n := by
  have upper := (accumulate b hh).trans (combined sat s F t a (start s).1 (root_room s _ e) hh)
  have low : 0 ≤ deficitAt z h := gap_nonneg z.floor hh
  unfold deficitAt gap at low upper
  rw [cash] at low upper
  have nn : 0 ≤ charge z.ctx z.val h := z.ctx.inc_nonneg _ _
  have eq := (Asymptotic.const_st_of_nonneg nn (sub_nonneg.mp low)).symm
  rw [eq,← map_sub] at low upper
  refine ⟨_,eq,?_,?_⟩
  · exact Asymptotic.const_le.mp ((map_zero (Asymptotic.const u)).le.trans low)
  · rw [factor_eq]
    exact Asymptotic.const_le.mp upper


end
end Erdos366.SiteGate
