import SK294Cost
import SK293End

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

def excess294 (c : ℂ) (m : ℕ) : ℝ := ‖c‖^m / (1-‖c‖)

theorem zero294 (c : ℂ) (hc : ‖c‖ < 1) :
    Tendsto (excess294 c) atTop (𝓝 0) := by
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hc).div_const (1-‖c‖)
  rwa [zero_div] at hh

theorem relative294 {ω : ℂ} {m : ℕ} (hw : IsPrimitiveRoot ω size[m])
    (c x u v h k z : ℂ) (hc : ‖c‖ < 1) (hx : ‖x‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖(∑ j : Fin size[m], extra292 c ((ω^j.val*z)^2*x)
        (ω^j.val*z*u) (ω^j.val*z*v) h k) / (size[m]:ℂ)‖ ≤
      excess294 c m * (Q (swap292 x) ![u,v] + local294 c h k) := by
  have hr : ‖-c*x‖ ≤ ‖c‖ := by
    rw [norm_mul,norm_neg]
    exact mul_le_of_le_one_right (norm_nonneg _) hx.le
  have hb := numerator294 c x u v h k hc hx
  have h₀ := (norm_nonneg _).trans hb
  rw [exact293 hw c x u v h k z hc hx hz,excess294,div_mul_eq_mul_div]
  refine (bound293 _ _ _ (hr.trans_lt hc) hz m).trans ?_
  apply le_trans _ (div_le_div_of_nonneg_left
    (mul_nonneg (pow_nonneg (norm_nonneg _) _) h₀) (sub_pos.mpr hc) (sub_le_sub_left hr _))
  exact div_le_div_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr _) hb (norm_nonneg _) (by positivity))
    (sub_nonneg.mpr (hr.trans hc.le))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.excess294
#print axioms Erdos366.Skeleton.Neutral.zero294
#print axioms Erdos366.Skeleton.Neutral.relative294
