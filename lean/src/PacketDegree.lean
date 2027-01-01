import JetEnd
import EnergyAllowance

/-! Keep the exact trace multiplier instead of bounding it by six.
The normalized allowance is larger at every fixed positive degree. -/
namespace Global366.SlotEnergy
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change RealLocal
open NumberField OAI.NumberTheory.Transcendence.Arith GainLink GainLink.Packet
open MeasureTheory Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
variable {P S L : Type} [Fintype P] [Fintype S] [Fintype L]
  {n : ℕ} {q : P → Profile (Aut K)} {f : S → Profile (Aut K)}
  {x y : K} {T : Family K}


def degreeBudget (δ : ℝ) (n : ℕ) := δ - (6*n/(n+2:ℝ))*0.0039725

theorem degree_two_budget :
    degreeBudget 0.0514157 2 = 0.0394982 ∧ degreeBudget 0.051 2 = 0.0390825 ∧
    degreeBudget 0.0514157 2 * (2 * Orders.J 2) = 0.3159856 := by
  norm_num [degreeBudget, Orders.J]

theorem degree_budget_gt (δ : ℝ) (n : ℕ) (hn : 0 < n) :
    δ - 6*0.0039725 < degreeBudget δ n := by
  obtain ⟨he,hlt⟩ := Orders.trace_factor hn
  unfold degreeBudget
  rw [← he]
  linarith only [hlt]

namespace Presentation
variable (d : Presentation x y P S L n) (Y : System K (Module.finrank ℚ K) n)

def DegreeCost (δ : ℝ) : Prop :=
  errors d.data x y n ≤ degreeBudget δ n * (Module.finrank ℚ K * Orders.J n)

theorem comparison_degree {δ : ℝ} (hi : Imaginary K)
    (h : Nonrational x y) (ht : Wdata x y T) (hy : RepresentsFamily Y x y T)
    (hn : 0 < n) (he : Even n) (hw : d.Weighted Y T) (hb : d.DegreeCost δ) :
    GainLink.charge T ≤ GainLink.allowance x y + δ := by
  have hsp := d.spectral Y hi h ht hy hn he hw
  have hj : 0 < Orders.J n := by unfold Orders.J; positivity
  have hdeg : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hfrac := (div_le_iff₀ (mul_pos hdeg hj)).mpr (show errors d.data x y n ≤ _ from hb)
  have htr : factor n / Orders.J n = 6*n/(n+2:ℝ) := (Orders.trace_factor hn).1
  have hp : 0 ≤ factor n / Orders.J n := by unfold RealLocal.factor; positivity
  have hval : Mesh.traceMesh.value (common K) / Module.finrank ℚ K ≤ 0.0039725 := by
    rw [Mesh.trace_value hi,mul_div_cancel_left₀ _ hdeg.ne']
    exact Fixed.source_limit
  unfold degreeBudget at hfrac
  rw [← htr] at hfrac
  linarith only [hsp,hfrac,mul_le_mul_of_nonneg_left hval hp]

end Presentation

def HasDegreePacket (x y : K) (δ : ℝ) : Prop :=
  ∃ (n : ℕ), 0 < n ∧ Even n ∧
    ∃ (P S L : Type) (_ : Fintype P) (_ : Fintype S) (_ : Fintype L)
      (d : Presentation x y P S L n), d.Regular ∧ d.DegreeCost δ

theorem degree_at_mark {δ : ℝ} (hc : WeightedComparison) (hp : HasDegreePacket x y δ)
    (hi : Imaginary K) (h : Nonrational x y) : AtMark x y δ := by
  intro U ht hs
  obtain ⟨n,hn,he,P,S,L,_,_,_,d,hr,hb⟩ := hp
  obtain ⟨Y,hy⟩ := family_exists ht n
  have hw := hc K hi x y h U ht ((slotStable_iff h).mpr hs) n hn he P S L d hr Y hy
  exact d.comparison_degree Y hi h ht hy hn he hw hb

end
end Global366.SlotEnergy
#print axioms Global366.SlotEnergy.degree_two_budget
#print axioms Global366.SlotEnergy.degree_budget_gt
#print axioms Global366.SlotEnergy.Presentation.comparison_degree
#print axioms Global366.SlotEnergy.degree_at_mark
