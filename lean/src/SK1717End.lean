import SK1699End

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


open Global366.GainLink.Packet
open scoped BigOperators NumberField NNRat
set_option maxHeartbeats 720000
set_option maxRecDepth 15500
omit [IsGalois ℚ E]
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀

theorem tail1717 (H D m n₀ : ℝ) :
    Tendsto (fun G : ℕ => H/(2*(G:ℝ)^2)*m*(D*((G:ℝ)^(1/8:ℝ)+Real.log 2+7)) +
      m*(G:ℝ)^(-2:ℝ)/2 + n₀*(G:ℝ)^(-2:ℝ)/4) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun G : ℕ => (G:ℝ)^(1/8:ℝ)/(G:ℝ)^2) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (show 0 < (15/8:ℝ) by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with G hG
    have h : 0 < (G:ℝ) := by exact_mod_cast hG
    rw [Function.comp_apply,← Real.rpow_sub_natCast h.ne']
    norm_num
  have h₂ : Tendsto (fun G : ℕ => (G:ℝ)^(-2:ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show 0 < (2:ℝ) by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  let A := H*m*D/2
  let B := A*(Real.log 2+7)+m/2+n₀/4
  have lim := (h₁.const_mul A).add (h₂.const_mul B)
  rw [mul_zero,mul_zero,add_zero] at lim
  refine lim.congr' (Eventually.of_forall fun G => ?_)
  have h : 0 ≤ (G:ℝ) := by positivity
  dsimp only [A,B]
  rw [Real.rpow_neg h,Real.rpow_two]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem room1717 (H : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ G : ℕ in atTop, H/(2*(G:ℝ)^2)*(Fintype.card U₀:ℝ)*
      ((Module.finrank ℚ E:ℝ)*((G:ℝ)^(1/8:ℝ)+Real.log 2+7)) +
      (Fintype.card U₀:ℝ)*(G:ℝ)^(-2:ℝ)/2 +
      (Fintype.card (Alphabet d ⊕ Y₀):ℝ)*(G:ℝ)^(-2:ℝ)/4 ≤ η/2 := by
  exact ((tail1717 H (Module.finrank ℚ E) (Fintype.card U₀) (Fintype.card (Alphabet d ⊕ Y₀))).eventually
    (ge_mem_nhds (half_pos hη)))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tail1717
#print axioms Erdos366.Skeleton.Neutral.room1717
