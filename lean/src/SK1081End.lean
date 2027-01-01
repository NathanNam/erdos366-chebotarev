import SK1080End
import SK288End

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


open Real
set_option maxHeartbeats 600000

def factor1081 (L S : ℝ) := 1 + (2*L+1)/S

def shift1081 (t S N F : ℝ) := max t (N*S + F) - t

def score1081 (L t S N F l : ℝ) := (S^2 + shift1081 t S N F) * l / factor1081 L S

theorem strict1081 {C L t S N F l : ℝ} (hC : 0 ≤ C) (hc : C ≤ L)
    (hn : N + |F| ≤ L) (hS : max 1 (2*C) < S) (ht : t ≤ C*S) (hl : 0 < l) :
    0 ≤ shift1081 t S N F ∧ 1 < factor1081 L S ∧
    0 < score1081 L t S N F l ∧ score1081 L t S N F l < (S^2 - t)*l := by
  have hmin := (le_max_left 1 (2*C)).trans hS.le
  have h₂ := (le_max_right 1 (2*C)).trans_lt hS
  have hs : 0 < S := zero_lt_one.trans_le hmin
  have hL : 0 ≤ L := hC.trans hc
  have hq : 1 < factor1081 L S := lt_add_of_pos_right _ (by positivity)
  have hq' := zero_lt_one.trans hq
  have hp : 0 ≤ shift1081 t S N F := sub_nonneg.mpr (le_max_left ..)
  have hb : max t (N*S + F) ≤ L*S := by
    refine max_le (ht.trans (mul_le_mul_of_nonneg_right hc hs.le)) ?_
    have h : F ≤ |F| * S := (le_abs_self F).trans (le_mul_of_one_le_right (abs_nonneg _) hmin)
    nlinarith only [h,mul_le_mul_of_nonneg_right hn hs.le]
  have hd : S^2/2 < S^2-t := by nlinarith only [ht,mul_lt_mul_of_pos_right h₂ hs]
  refine ⟨hp,hq,by unfold score1081; positivity,?_⟩
  rw [score1081,div_lt_iff₀ hq',mul_right_comm (S^2-t) l]
  apply mul_lt_mul_of_pos_right _ hl
  rw [factor1081,mul_add,mul_one,← mul_div_assoc,shift1081]
  suffices h : L*S < (S^2-t)*(2*L+1)/S by linarith only [h,hb]
  rw [lt_div_iff₀ hs]
  nlinarith only [sq_pos_of_pos hs,mul_lt_mul_of_pos_right hd (show 0 < 2*L+1 by positivity)]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.factor1081
#print axioms Erdos366.Skeleton.Neutral.shift1081
#print axioms Erdos366.Skeleton.Neutral.score1081
#print axioms Erdos366.Skeleton.Neutral.strict1081
