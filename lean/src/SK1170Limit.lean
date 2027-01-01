import SK1160Install

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Real Finset PowerPrice

/-- Spectral 5089–5101. The common exponential remainder of the library
upper bounds, after taking the spacing limit. -/
def remainder1170 (M d α : ℝ) := (M * exp (-1) + d) * exp (-2 * α) / 2

theorem remainderZero1170 (M d : ℝ) :
    Tendsto (remainder1170 M d) atTop (𝓝 0) := by
  have ht : Tendsto (fun α : ℝ => -2*α) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
  have hh := ((Real.tendsto_exp_atBot.comp ht).const_mul (M * exp (-1) + d)).div_const 2
  rw [mul_zero,zero_div] at hh
  exact hh

/-- The mode M and cascade shifts are different. In the cascade the
mass cancels exactly out of the exponential remainder on each leg. -/
theorem debitLimit1170 {J D : Type} [Fintype J] [Fintype D] (R α : ℝ)
    (mass : J → ℝ) (m : D → ℝ) (hmass : ∀ i, 0 < mass i) (hm : ∀ i, 0 < m i) :
    Tendsto (fun S => (∑ i, cost1082 1 (mass i) (α + 1/2) S) +
        ∑ i, cost1082 R (m i) (α + log (m i)/2) S)
      atTop (𝓝 ((∑ i, mass i * (α + (1 - eulerMascheroniConstant)/2)) +
        (∑ i, m i * (α + (log (m i) - eulerMascheroniConstant)/2)) +
        remainder1170 (∑ i, mass i) (Fintype.card D) α)) := by
  have h := (tendsto_finsetSum (s:=univ) fun i _ => tend1082 1 (α + 1/2) (hmass i)).add
    (tendsto_finsetSum (s:=univ) fun i _ => tend1082 R (α + log (m i)/2) (hm i))
  have ha (i : J) : mass i * lossRate (α + 1/2) =
      mass i * (α + (1 - eulerMascheroniConstant)/2) + mass i * (exp (-1) * exp (-2*α)/2) := by
    rw [lossRate, show -2*(α+1/2) = -1 + -2*α by ring, exp_add]
    ring
  have hb (i : D) : m i * lossRate (α + log (m i)/2) =
      m i * (α + (log (m i) - eulerMascheroniConstant)/2) + exp (-2*α)/2 := by
    rw [lossRate, show -2*(α+log (m i)/2) = -2*α + -log (m i) by ring, exp_add,
      exp_neg (log (m i)), exp_log (hm i)]
    have hi := (hm i).ne'
    field_simp
    ring
  simp only [ha, hb, sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul] at h
  convert h using 2
  unfold remainder1170
  simp only [← sum_mul]
  ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.remainder1170
#print axioms Erdos366.Skeleton.Neutral.remainderZero1170
#print axioms Erdos366.Skeleton.Neutral.debitLimit1170
