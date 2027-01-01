import BA78Angular


namespace Erdos366.MatchCarry
open Erdos366.TapPrice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.Literal
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
open Erdos366.RawPacket
open Erdos366.DigitMotion
open Erdos366.Projection
open Erdos366.SharedEval
open Erdos366.GuardShift
variable {ι : Type} [Fintype ι] {w c : ι → ℝ} {n : ι → ℕ} {x K B ε ρ : ℝ} {j : ℕ}

theorem higher_gain (hx : 0 ≤ x) (hk : 0 < K) (hb : 0 < B)
    (hw : ∀ i, c i / 2 ≤ w i) (hc : ∀ i, 0 < c i) {l : ι}
    (hl : c l * K ≤ n l) (hr : ρ ≤ (c l / 2) / B) :
    (∑ i, w i * nominal x K (c i) (n i)) + ρ*x ≤ ∑ i, w i * raised x K B (c i) (n i) := by
  have lw : ∀ i, 0 ≤ w i := fun i => (half_pos (hc i)).le.trans (hw i)
  have e : nominal x K (c l) (n l) ≤ -x := by
    apply (div_le_iff₀ (hc l)).mpr
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ hk).mpr hl) hx]
  let g := fun i => w i * raised x K B (c i) (n i) - w i * nominal x K (c i) (n i)
  have ge : ∀ i, 0 ≤ g i := fun i => sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (lw i))
  have single : ρ*x ≤ g l := by
    have lb : -x + x/B ≤ raised x K B (c l) (n l) := le_max_right _ _
    have v := (mul_le_mul_of_nonneg_right (hr.trans (div_le_div_of_nonneg_right (hw l) hb.le)) hx)
    rw [div_mul_eq_mul_div,mul_div_assoc] at v
    exact v.trans (by unfold g; rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (by linarith) (lw l))
  have step := single.trans (Finset.single_le_sum (f := g) (fun i _ => ge i) (Finset.mem_univ l))
  unfold g at step
  rw [Finset.sum_sub_distrib] at step
  linarith only [step]

theorem lower_gain (hx : 0 ≤ x) (hk : 0 < K)
    {m : ℕ} (hlt : m < j) (hr : ρ ≤ 1/K) :
    -((j:ℝ)/K*x) + ρ*x ≤ -((m:ℝ)/K*x) := by
  have hm : (m:ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
  have a := div_le_div_of_nonneg_right hm hk.le
  rw [add_div] at a
  linarith only [mul_le_mul_of_nonneg_right a hx, mul_le_mul_of_nonneg_right hr hx]

end
end Erdos366.MatchCarry
