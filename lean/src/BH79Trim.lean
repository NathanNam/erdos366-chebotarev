import BG79Finish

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

variable {L M : Sector}

theorem broaden (T : Series u) (F : Type) [Field F] [Finite F] (n : ℕ) (l : L ≤ B) :
    Floor (factor T L n F) B (fun _ => id) := by
  obtain ⟨a,b⟩ := factor_floor T L n F
  refine ⟨?_,b⟩
  filter_upwards [a] with i e
  exact e.mono l

/-- A fresh pair may be restricted to any two subsectors to prove
a lower bound on the price of the original product mask. -/
theorem trim (T : Series u) (F : Type) [Field F] [Finite F] (n : ℕ)
    (s : Shares B C J) (l : B ≤ I) (r : C ≤ I) (j : J ≤ I)
    (bl : L ≤ B) (cr : M ≤ C) (hh : 0 ≤ h) :
    loss T F I B C J n h ≤ loss T F I L M J n h := by
  have e := two_inputs s l r j (fun _ => convolution n F) hh
    (factor_floor T B n F) (factor_floor T C n F)
    (broaden T F n bl) (broaden T F n cr)
  rw [atom_zero T F B n (by positivity),atom_zero T F C n (by positivity),add_zero,add_zero] at e
  exact e

theorem trimmed_price (sat : Segre.Saturated T) (F : Type) [Field F] [Finite F] (n : ℕ)
    (s : Shares B C J) (l : B ≤ I) (r : C ≤ I) (j : J ≤ I)
    (gi : g.all = I) (bl : g.left ≤ B) (cr : g.right ≤ C)
    (mj : g.mid ≤ J) (hh : 0 ≤ h) :
    Asymptotic.const u (h*g.ω*Real.log (Nat.card F)*
      (2*(n:ℝ)*(1-10*g.η)-Real.sqrt (2*(n:ℝ)))) ≤ cost0 T F I B C J n h := by
  subst I
  have e := trim T F n s l r j bl cr hh
  unfold loss at e
  have a : cost0 T F g.all g.left g.right J n h ≤ cost0 T F g.all B C J n h := by
    rw [sub_eq_add_neg,sub_eq_add_neg] at e
    exact neg_le_neg_iff.mp (le_of_add_le_add_left e)
  rw [raw_bill T F j] at a
  exact (lower sat mj j n F hh).trans a


end
end Erdos366.SiteGate
