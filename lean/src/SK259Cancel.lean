import SK258Score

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


/-- The two slots have total mass q+m, whereas rawOne only charges
the width m in its Euler constant term. The terminal mass q survives. -/
theorem cancel259 {q m A d y : ℝ} (hq : 0 < q) (hm : 0 < m) (hA : 0 < A)
    (hd : 0 < d) (hy : 0 < y) (α : ℝ) :
    (q+m)/2 + (m*Real.log A+q*Real.log d)/2 -
      (m*(Real.log ((m*A/y^2)/((q+m)*Real.exp (-2*α)))/2) +
       q*(Real.log ((q*d)/((q+m)*Real.exp (-2*α)))/2)) + (q+m)*PowerPrice.lossRate α =
    rawOne (q,q+m)/2 + m*Real.log y + (q+m)*Real.exp (-2*α)/2 +
      q*(1-Real.eulerMascheroniConstant)/2 := by
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul hm.ne' hA.ne', Real.log_mul hq.ne' hd.ne',
    Real.log_mul (add_pos hq hm).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow]
  simp only [rawOne, add_sub_cancel_left, PowerPrice.lossRate]
  push_cast
  ring

/-- At positive terminal mass, discarding the residual term gives a
strict underestimate at every choice of scaling. -/
theorem strict259 {q m A d y : ℝ} (hq : 0 < q) (hm : 0 < m) (hA : 0 < A)
    (hd : 0 < d) (hy : 0 < y) (α : ℝ) :
    rawOne (q,q+m)/2 + m*Real.log y + (q+m)*Real.exp (-2*α)/2 <
    (q+m)/2 + (m*Real.log A+q*Real.log d)/2 -
      (m*(Real.log ((m*A/y^2)/((q+m)*Real.exp (-2*α)))/2) +
       q*(Real.log ((q*d)/((q+m)*Real.exp (-2*α)))/2)) + (q+m)*PowerPrice.lossRate α := by
  rw [cancel259 hq hm hA hd hy]
  have hg : 0 < 1-Real.eulerMascheroniConstant := by
    linarith only [Real.eulerMascheroniConstant_lt_two_thirds]
  exact lt_add_of_pos_right _ (by positivity)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cancel259
#print axioms Erdos366.Skeleton.Neutral.strict259
