import SK953End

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


open MeasureTheory Set Real Profile
variable {l S C : ℝ}
set_option maxHeartbeats 4600000
set_option maxRecDepth 26000

theorem band954 (hc : 0 ≤ C) (hs : C < S) :
    strip953 S C l = (Icc (S*l/(S+C)) (S*l/(S-C))).indicator (fun _ => C) := by
  have hp := hc.trans_lt hs
  funext r
  have he : S * |r-l| ≤ C*r ↔ r ∈ Icc (S*l/(S+C)) (S*l/(S-C)) := by
    rw [← le_div_iff₀' hp,abs_le,mem_Icc,div_le_iff₀ (by linarith : 0 < S+C),
      le_div_iff₀ (sub_pos.mpr hs),neg_le,le_div_iff₀ hp,le_div_iff₀ hp]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  unfold strip953
  split
  · rename_i h
    exact (Set.indicator_of_mem (he.mp h) (fun _ => C)).symm
  rename_i h
  exact (Set.indicator_of_notMem (mt he.mpr h) (fun _ => C)).symm

theorem exact954 (hl : 0 < l) (hc : 0 ≤ C) (hs : C < S) :
    Integrable (strip953 S C l) logHaar ∧
    ∫ r, strip953 S C l r ∂logHaar = (log (S+C) - log (S-C))*C := by
  have hp := hc.trans_lt hs
  have h₁ : 0 < S+C := by positivity
  have h₂ := sub_pos.mpr hs
  have h₃ := mul_pos hp hl
  have ha := div_pos h₃ h₁
  have hb := div_pos h₃ h₂
  have hab : S*l/(S+C) ≤ S*l/(S-C) := div_le_div_of_nonneg_left h₃.le h₂ (by linarith)
  rw [band954 hc hs]
  constructor
  · apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact integrableOn_const (by rw [logHaar_Icc ha hb]; exact ENNReal.ofReal_ne_top)
  rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
    logHaar_real_Icc ha hab,log_div h₃.ne' h₂.ne',log_div h₃.ne' h₁.ne']
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.band954
#print axioms Erdos366.Skeleton.Neutral.exact954
