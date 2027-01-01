import SK294Spin
import SK294Relative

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


open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 7800000

local notation "size[" n "]" => 2*((n:ℕ)+1)

open Finset
open scoped BigOperators
variable {ω : ℂ} {m : ℕ} (hw : IsPrimitiveRoot ω size[m])

include hw in
theorem unit294 (j : Fin size[m]) : ‖ω^j.val‖ = 1 := by
  rw [norm_pow,hw.norm'_eq_one (by omega),one_pow]

theorem realMean294 (f : Fin size[m] → ℂ) :
    (𝔼 j, (f j).re) ≤ ‖(∑ j, f j)/(size[m]:ℂ)‖ := by
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin,← Complex.re_sum]
  refine le_trans ?_ (Complex.re_le_norm _)
  have he : (size[m]:ℂ) = ((↑(2*(m+1) : ℕ) : ℝ) : ℂ) := by push_cast; rfl
  rw [he,Complex.div_ofReal_re]

/-- Relative loss for one complete pair update. No upper bound on the
incoming signal, and no separation of its disk parameter from one. -/
theorem budget294 (s : State294) (c h k : ℂ) (hc : ‖c‖ < 1) :
    (𝔼 j : Fin size[m], value294 (step294
      (spin294 s (ω^j.val) (ω^j.val) (unit294 hw j) (unit294 hw j)) c h k hc)) ≤
      (1+2*excess294 c m) * (value294 s + local294 c h k) := by
  have : NeZero (2*(m+1)) := ⟨by omega⟩
  have hh := relative294 hw c s.x s.u s.v h k 1 hc s.inside (by simp)
  simp only [mul_one] at hh
  simp_rw [stepValue294]
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect]
  have ht := (realMean294 _).trans hh
  unfold value294
  linarith only [ht]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.unit294
#print axioms Erdos366.Skeleton.Neutral.realMean294
#print axioms Erdos366.Skeleton.Neutral.budget294
