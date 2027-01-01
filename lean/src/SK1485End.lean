import SK1484End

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


open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

variable {a b y Z h : ℝ} {M N : ℕ}

def critical1485 := (3+sqrt 17)/2

theorem critical_eq1485 :
    2 < critical1485 ∧ critical1485^2-3*critical1485-2 = 0 := by
  have hr := sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  have hs := sqrt_nonneg (17:ℝ)
  unfold critical1485
  constructor <;> nlinarith

theorem slope1485 (ha : 1 < a) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, slope1484 c = (cost1484 b - cost1484 a)/(b-a) :=
  exists_hasDerivAt_eq_slope cost1484 slope1484 hab
    (fun _ hx => (deriv1484 (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun _ hx => deriv1484 (ha.trans hx.1))

theorem minimum1485 (ha : 1 < a) : cost1484 critical1485 ≤ cost1484 a := by
  obtain ⟨hp,he⟩ := critical_eq1485
  have ht : 1 < critical1485 := by linarith
  rcases lt_trichotomy a critical1485 with h|h|h
  · obtain ⟨c,⟨h₁,h₂⟩,h₃⟩ := slope1485 ha h
    have hu : 0 < critical1485+c-3 := by linarith
    have hv : 0 < c+1 := by linarith
    have hs : slope1484 c ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (by nlinarith only [he,mul_pos (sub_pos.mpr h₂) hu]) (mul_nonneg (sq_nonneg _) hv.le)
    rw [h₃,div_le_iff₀ (sub_pos.mpr h),zero_mul] at hs
    exact sub_nonpos.mp hs
  · rw [h]
  · obtain ⟨c,⟨h₁,h₂⟩,h₃⟩ := slope1485 ht h
    have hu : 0 < critical1485+c-3 := by linarith
    have hv : 0 < c+1 := by linarith
    have hs : 0 ≤ slope1484 c := div_nonneg
      (by nlinarith only [he,mul_pos (sub_pos.mpr h₁) hu]) (mul_nonneg (sq_nonneg _) hv.le)
    rw [h₃,le_div_iff₀ (sub_pos.mpr h),zero_mul] at hs
    exact sub_nonneg.mp hs


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.critical1485
#print axioms Erdos366.Skeleton.Neutral.critical_eq1485
#print axioms Erdos366.Skeleton.Neutral.slope1485
#print axioms Erdos366.Skeleton.Neutral.minimum1485
