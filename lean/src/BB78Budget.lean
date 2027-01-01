import BB78Route


namespace Erdos366.GateHeat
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
open Erdos366.MatchCarry

variable {β δ : Type} {I : Sector} {r : Tree β δ}
variable [Fintype β] {c w : β → ℝ} {n : β → ℕ}
    {K B ρ ε h s Z x : ℝ} {j : ℕ}

/-- Worst deviation of each leaf share. The two extrema can use different
equilibria. The sum of these bounds is a sufficient test. -/
def widthAt (r : Tree β δ) (c : β → ℝ) (i : β) :=
  max (c i - lowerWeight r i) (upperWeight r i - c i)

def loss (r : Tree β δ) (c : β → ℝ) := ∑ i, widthAt r c i / c i

theorem loss_bound (o : Situated I r) (p : Route r w) (hc : ∀ i, 0 < c i) :
    ∑ i, |w i - c i| / c i ≤ loss r c := by
  apply Finset.sum_le_sum
  intro i _
  refine div_le_div_of_nonneg_right ?_ (hc i).le
  obtain ⟨l,u⟩ := interval o p i
  apply abs_le.mpr
  unfold widthAt
  exact ⟨by linarith only [l,le_max_left (c i - lowerWeight r i) (upperWeight r i - c i)],
    le_trans (sub_le_sub u le_rfl) (le_max_right _ _)⟩

theorem half_weight (hc : ∀ i, 0 < c i) (h : ∑ i, |w i - c i| / c i ≤ 1/2) (i : β) :
    c i / 2 ≤ w i := by
  have l := Finset.single_le_sum (f := fun i => |w i - c i| / c i)
    (fun j _ => div_nonneg (abs_nonneg _) (hc j).le) (Finset.mem_univ i)
  have e := (div_le_iff₀ (hc i)).mp (l.trans h)
  linarith only [(abs_le.mp e).1]

structure Budget (r : Tree β δ) (c : β → ℝ) (n : β → ℕ)
    (j : ℕ) (K B ε ρ : ℝ) : Prop where
  length : 0 < K
  bounded : K ≤ B
  positive : ∀ i, 0 < c i
  position : (j:ℝ) < K
  index : (∑ i, n i) ≤ j
  error : loss r c ≤ ε
  small : ε ≤ 1/2
  saving : ((∑ i, n i) < j ∧ ρ ≤ 1/B) ∨
    ∃ i, c i * K ≤ n i ∧ ρ ≤ (c i / 2)/B

theorem within_budget (o : Situated I r) (p : Route r w) (e : Budget r c n j K B ε ρ) :
    Conditions c w n j K B ε ρ := by
  have a := (loss_bound o p e.positive).trans e.error
  exact ⟨e.length,e.bounded,e.positive,half_weight e.positive (a.trans e.small),
    e.position,e.index,a,e.saving⟩

end
end Erdos366.GateHeat
