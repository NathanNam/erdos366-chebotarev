import BT78Finish

namespace Erdos366.ShadowHeight
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Beal.Cone.Proof OAI.NumberTheory.Beal.Cone.Body
open OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.CascadeGate Erdos366.Nested Erdos366.Carry Erdos366.CarryCut Erdos366.Splice
open Erdos366.QuotientTerm Erdos366.BaseChange
open scoped Classical
open Filter Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx)
open Erdos366.LeafScale
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs

open Erdos366.ShadowGate

variable {β ι : Type} [Fintype ι] [DecidableEq ι] {G e : ℕ}

/-- Sum by occurrence, so repeated labels are counted again. -/
def total (a : β → ℝ) : Tree β Unit → ℝ
  | .leaf _ n => a n
  | .node _ _ l r => total a l + total a r

def fee (F : Law ι) := log (1 + ∑ j, rowMass F j)

theorem account (F : Law ι) (S : ℝ) (a : β → ℝ) (t : Tree β Unit) :
    sizeCost S (fun _ => F) a t =
      total a t + (nodes t:ℝ) * (fee F + 2*S) := by
  induction t with
  | leaf => simp [sizeCost,total,nodes]
  | node _ _ l r il ir =>
    rw [sizeCost,total,nodes,il,ir]
    push_cast
    unfold fee
    ring

/-- One log bound on every integral structure constant suffices. -/
theorem fee_bound {F : Law ι} {L : ℝ} (hl : 0 ≤ L) (he : 0 < e)
    (hc : Fintype.card ι = batch G * e)
    (h : ∀ i j, Bound L (F (basis i) (basis j))) :
    fee F ≤ log 2 + 3*((log G)^2 + 1 + log e) + L := by
  let k : ℝ := Fintype.card ι
  have one : 1 ≤ k := by
    unfold k
    have hp : 0 < batch G := by exact_mod_cast batch_pos G
    exact_mod_cast show 1 ≤ Fintype.card ι from hc.symm ▸ Nat.mul_pos hp he
  have kp : 0 < k := zero_lt_one.trans_le one
  have lk : log k ≤ (log G)^2 + 1 + log e := by
    unfold k
    rw [hc,Nat.cast_mul,log_mul (batch_pos G).ne' (by positivity)]
    exact add_le_add_left (log_batch G).2 _
  have r : (∑ j, rowMass F j) ≤ k^3 * exp L := by
    calc
      _ ≤ ∑ _j : ι, ∑ _l : ι, ∑ _q : ι, exp L := by
        apply Finset.sum_le_sum
        intro j _
        unfold rowMass
        apply Finset.sum_le_sum
        intro l _
        apply Finset.sum_le_sum
        exact fun q _ => h l q j
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,k];ring
  have b : 1 ≤ k^3 * exp L :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one) (one_le_exp hl)
  have pos : 0 < 1 + ∑ j, rowMass F j := by unfold rowMass; positivity
  calc
    _ ≤ log (2*(k^3 * exp L)) := log_le_log pos (by linarith only [r,b])
    _ = log 2 + 3*log k + L := by
      rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
        log_exp,log_pow]
      push_cast
      ring
    _ ≤ _ := by linarith only [lk]

theorem output_bound {F : Law ι} {L : ℝ} (hl : 0 ≤ L) (he : 0 < e)
    (hc : Fintype.card ι = batch G * e)
    (h : ∀ i j, Bound L (F (basis i) (basis j)))
    {a : β → ℝ} {t : Tree β Unit} {v : Vec ι}
    (hv : Bound (sizeCost (slack G) (fun _ => F) a t) v) :
    Bound (total a t + (nodes t:ℝ) *
      (log 2 + 3*((log G)^2 + 1 + log e) + L + 2*(log G)^5)) v := by
  rw [account] at hv
  intro j
  refine (hv j).trans (exp_le_exp.mpr ?_)
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_left (fee_bound hl he hc h) _) (Nat.cast_nonneg _)) _

end
end Erdos366.ShadowHeight
