import BA78Gain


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

/-- One possible path of gate interpolations. B is the maximum length and
K the local length. All errors, slopes and gains are dimensionless. -/
structure Conditions (c w : ι → ℝ) (n : ι → ℕ) (j : ℕ) (K B ε ρ : ℝ) : Prop where
  length : 0 < K
  bounded : K ≤ B
  positive : ∀ i, 0 < c i
  weight : ∀ i, c i / 2 ≤ w i
  position : (j:ℝ) < K
  index : (∑ i, n i) ≤ j
  error : ∑ i, |w i - c i| / c i ≤ ε
  saving : ((∑ i, n i) < j ∧ ρ ≤ 1/B) ∨
    ∃ i, c i * K ≤ n i ∧ ρ ≤ (c i / 2)/B

theorem margin (hx : 0 ≤ x) (e : Conditions c w n j K B ε ρ) :
    -((j:ℝ)/K*x) + (ρ-ε)*x ≤ ∑ i, w i * raised x K B (c i) (n i) := by
  have hk := e.length
  have hb := lt_of_lt_of_le hk e.bounded
  have hj : (↑(∑ i, n i):ℝ) ≤ j := by exact_mod_cast e.index
  have hn : ∀ i, (n i:ℝ) ≤ K := by
    intro i
    have b := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (Nat.cast_le.mpr b).trans (hj.trans e.position.le)
  have ang := angular_sum hx hk e.positive hn e.error
  rcases e.saving with ⟨lt,hr⟩ | ⟨l,hl,hr⟩
  · have g := lower_gain hx hk lt (hr.trans (one_div_le_one_div_of_le hk e.bounded))
    refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (le_max_left (nominal x K (c i) (n i)) (-x + x/B))
      ((half_pos (e.positive i)).le.trans (e.weight i))))
    linarith only [ang,g]
  · have g := higher_gain hx hk hb e.weight e.positive hl hr
    have ord := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hj hk.le) hx
    linarith only [ang,g,ord]

end
end Erdos366.MatchCarry
