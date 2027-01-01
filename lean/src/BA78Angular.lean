import BA78Fiber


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

def nominal (x K c : ℝ) (n : ℕ) := -((n:ℝ)/K*x)/c
def raised (x K B c : ℝ) (n : ℕ) := max (nominal x K c n) (-x + x/B)

theorem angular (hx : 0 ≤ x) (hk : 0 < K) {d c : ℝ} (hc : 0 < c)
    {n : ℕ} (hn : (n:ℝ) ≤ K) :
    -((n:ℝ)/K*x) - |d-c|/c*x ≤ d*nominal x K c n := by
  have ha := (div_le_iff₀ hk).mpr (show (n:ℝ) ≤ 1*K by simpa using hn)
  have hb : 0 ≤ (n:ℝ)/K*x := by positivity
  have he := mul_le_mul_of_nonneg_right (le_abs_self (d-c)) hb
  have hf := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hx) (abs_nonneg (d-c))
  unfold nominal
  rw [div_mul_eq_mul_div |d-c| c x,← mul_div_assoc,le_div_iff₀ hc,sub_mul,div_mul_cancel₀ _ hc.ne']
  linarith only [he.trans hf]

theorem angular_sum (hx : 0 ≤ x) (hk : 0 < K) (hc : ∀ i, 0 < c i)
    (hn : ∀ i, (n i:ℝ) ≤ K) (he : ∑ i, |w i - c i| / c i ≤ ε) :
    -((↑(∑ i, n i):ℝ)/K*x) - ε*x ≤ ∑ i, w i * nominal x K (c i) (n i) := by
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => angular (d := w i) hx hk (hc i) (hn i)))
  rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,← Finset.sum_mul,← Finset.sum_div,
    ← Finset.sum_mul,Nat.cast_sum]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right he hx) _

end
end Erdos366.MatchCarry
