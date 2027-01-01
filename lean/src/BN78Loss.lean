import BN78Angles
import BN78Sizes

namespace Erdos366.AgreeGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.BaseChange Erdos366.SharedEval
open Erdos366.ReplaceGate Erdos366.SiteGate
variable {α : Type} {u : Ultrafilter α} {T : Series u}
open Erdos366.TapPrice Erdos366.QuotientTerm Erdos366.RecursiveGate
open Erdos366.GateHeat hiding ambient
open Erdos366.FreshGate (ambient)
open Erdos366.SupplyGate (one_step)
variable {β γ : Type} {tag : β → Sector} {k : ℕ}
    {m : β → ℕ} {J : Sector} {s : Tree β Unit} {R δ : ℝ}
    {l : Layout ambient J k}

def allowance (D : ℕ) (δ : ℝ) := (4:ℝ)^D * (D:ℝ) * δ

theorem width_le [Fintype β] (q : Scale R δ)
    (p : Facing δ (pivot J) J) (e : |pivot J| + space δ (plan l) ≤ R*δ)
    (dir : Directed δ l) (idx : Indexed l tag m s) (hk : 0 < k) (i : β) :
    widthAt s (share m k) i ≤ (Erdos366.SiteGate.depth (plan l):ℝ)*δ := by
  have kp : (0:ℝ) < k := by exact_mod_cast hk
  have a := extremes q p e dir idx (a := 0) (singletonWeight i)
    (by intro b; simp only [singletonWeight]; split <;> norm_num)
  have b := extremes q p e dir idx (a := -1) (fun j => -singletonWeight i j)
    (by intro b; simp only [singletonWeight]; split <;> norm_num)
  have l₁ : mean (singletonWeight i) s = share m k i := by
    rw [share,eq_div_iff kp.ne',mul_comm]
    have f := mean_formula idx (singletonWeight i)
    simpa [singletonWeight] using f.symm
  have l₂ : mean (fun j => -singletonWeight i j) s = -(share m k i) := by
    rw [← l₁]
    apply mul_left_cancel₀ kp.ne'
    rw [← mean_formula idx,mul_neg,← mean_formula idx]
    simp [Finset.sum_neg_distrib]
  rw [l₁] at a
  rw [l₂] at b
  unfold widthAt lowerWeight upperWeight
  exact max_le (by linarith only [(abs_le.mp a).1]) (by linarith only [(abs_le.mp b).1])

theorem loss_le [Fintype β] (q : Scale R δ)
    (p : Facing δ (pivot J) J) (e : |pivot J| + space δ (plan l) ≤ R*δ)
    (dir : Directed δ l) (idx : Indexed l tag m s) (hk : 0 < k) :
    loss s (share m k) ≤ allowance (Erdos366.SiteGate.depth (plan l)) δ := by
  let D := Erdos366.SiteGate.depth (plan l)
  have hp := q.pos
  have non : 0 ≤ (D:ℝ)*δ := by positivity
  have up (i : β) : widthAt s (share m k) i / share m k i ≤
      (D:ℝ)*δ * 2^D := by
    rw [div_le_iff₀ (share_pos idx hk i),mul_assoc]
    exact (width_le q p e dir idx hk i).trans (le_mul_of_one_le_right non (share_bound idx hk i))
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => up i))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (cardinal idx hk) (by positivity)).trans ?_
  change 2^D * ((D:ℝ)*δ * 2^D) ≤ allowance D δ
  unfold allowance
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
  exact le_of_eq (by ring)

end
end Erdos366.AgreeGate
