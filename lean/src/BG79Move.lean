import BG79Rotation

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

/-- One direction of comparison for a fresh local price and the fresh
price in the common frame. No assertions about dependent inputs. -/
def Move (T : Series u) (F : Type) [Field F] [Finite F] (d c U : ℝ)
    (I B C J : Sector) (n : ℕ) : Prop :=
  ∃ (L : Sector) (g : Angle), Fits d L g ∧ L.lo = -L.hi ∧
    angular J = angular L ∧ L.mass ≤ U ∧
    ∀ h : ℝ, 0 ≤ h →
      cost0 T F g.all g.left g.right L n h ≤ cost0 T F I B C J n h +
        Asymptotic.const u (h*U*Real.log (Nat.card F)*(c*d^2*(2*(n:ℝ))))

def allowance (d c U q h : ℝ) (k : ℕ) :=
  h*U*q*(Real.sqrt (k:ℝ)+(72*d+c*d^2)*(k:ℝ))

theorem move_bound (s : Segre.Saturated T) (hd : 0 ≤ d)
    (e : Move T F d c U I B C J n) (hh : 0 ≤ h) :
    loss T F I B C J n h ≤ Asymptotic.const u (allowance d c U (Real.log (Nat.card F)) h (2*n)) := by
  obtain ⟨L,g,fit,sym,width,le,price⟩ := e
  have hq : 0 ≤ Real.log (Nat.card F) := Real.log_nonneg (by exact_mod_cast Finite.one_lt_card.le)
  have m : volume T J (fun _ => Vec (2*n) F) h ≤ volume T L (fun _ => Vec (2*n) F) h := by
    rw [cash,cash,Asymptotic.const_le]
    gcongr
    exact turns_le width sym
  have main := known s fit F n hh
  have first : loss T F I B C J n h ≤ loss T F g.all g.left g.right L n h +
      Asymptotic.const u (h*U*Real.log (Nat.card F)*(c*d^2*(2*(n:ℝ)))) := by
    unfold loss
    apply (sub_le_sub m le_rfl).trans
    exact (sub_le_sub le_rfl (sub_le_iff_le_add.mpr (price h hh))).trans_eq
      (by abel)
  refine (first.trans (add_le_add main le_rfl)).trans ?_
  rw [← map_add,Asymptotic.const_le]
  unfold allowance
  push_cast
  have r : 0 ≤ Real.sqrt (2*(n:ℝ))+72*d*(2*(n:ℝ)) := by positivity
  have k := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le hh) hq) r
  linarith only [k]

end
end Erdos366.ReplaceGate
