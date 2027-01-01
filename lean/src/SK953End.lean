import SK950End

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
set_option maxHeartbeats 4600000
set_option maxRecDepth 25000

def strip953 (S C l r : ℝ) := if S * |r-l| ≤ C*r then C else 0

theorem nonneg953 {C : ℝ} (hc : 0 ≤ C) (S l r : ℝ) : 0 ≤ strip953 S C l r := by
  unfold strip953
  split
  · exact hc
  exact le_rfl

theorem sign953 {S C l r D x : ℝ} (hc : 0 ≤ C) (hs : 0 ≤ S)
    (hd : S ≤ D) (hr : 0 < r)
    (he : |x - (D - D*l/r)| ≤ C) :
    max 0 x ≤ (if l < r then x else 0) + strip953 S C l r := by
  have h₀ := abs_le.mp he
  have h₁ : 0 ≤ D := hs.trans hd
  by_cases h : l < r
  · rw [ite_eq_left h]
    refine max_le ?_ (le_add_of_nonneg_right (nonneg953 hc ..))
    have h₂ : 0 ≤ D - D*l/r := sub_nonneg.mpr ((div_le_iff₀ hr).mpr
      (mul_le_mul_of_nonneg_left h.le h₁))
    unfold strip953
    split
    · linarith only [h₂,h₀.1]
    rename_i e
    rw [abs_of_pos (sub_pos.mpr h)] at e
    have h₃ := (not_le.mp e).trans_le (mul_le_mul_of_nonneg_right hd (sub_pos.mpr h).le)
    have h₄ : D*l/r ≤ D-C := (div_le_iff₀ hr).mpr (by linarith only [h₃])
    linarith only [h₀.1,h₄]
  rw [ite_eq_right h,zero_add]
  refine max_le (nonneg953 hc ..) ?_
  have h₂ : D - D*l/r ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hr).mpr
    (mul_le_mul_of_nonneg_left (not_lt.mp h) h₁))
  unfold strip953
  split
  · linarith only [h₂,h₀.2]
  rename_i e
  rw [abs_of_nonpos (sub_nonpos.mpr (not_lt.mp h))] at e
  have h₃ := (not_le.mp e).trans_le (mul_le_mul_of_nonneg_right hd
    (neg_nonneg.mpr (sub_nonpos.mpr (not_lt.mp h))))
  have h₄ : D+C ≤ D*l/r := (le_div_iff₀ hr).mpr (by linarith only [h₃])
  linarith only [h₀.2,h₄]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.strip953
#print axioms Erdos366.Skeleton.Neutral.nonneg953
#print axioms Erdos366.Skeleton.Neutral.sign953
