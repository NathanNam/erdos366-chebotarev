import SK768End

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


set_option maxHeartbeats 2800000
variable {r a b d e t : ℝ}

theorem ratio769 (hr : 1 < r) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (he : 0 < e) (hab : a ≤ r*b) (hde : d ≤ r*e) (hed : e ≤ r*d) :
    e/(b+e) - r*(d/(a+d)) < pot768 r (b/a) - pot768 r ((b+e)/(a+d)) := by
  let s := d/(a+d)
  let q := e/d
  let y := (b+e)/(a+d)
  have hs : 0 < s := div_pos hd (add_pos ha hd)
  have hl : s < 1 := (div_lt_one (add_pos ha hd)).mpr (lt_add_of_pos_left d ha)
  have hq : 1 ≤ r*q := by
    rw [show r*q = r*e/d by exact (mul_div_assoc _ _ _).symm]
    exact (one_le_div hd).mpr hde
  have hq' : q ≤ r := (div_le_iff₀ hd).mpr hed
  have hy : y = (1-s)*(b/a) + s*q := by
    unfold y s q
    field_simp
    ring
  have h₁ : 1 ≤ r*y := by
    unfold y
    rw [← mul_div_assoc]
    exact (one_le_div (add_pos ha hd)).mpr (by linarith only [hab,hde])
  have hp : 0 < y := div_pos (add_pos hb he) (add_pos ha hd)
  have h : e/(b+e) - r*(d/(a+d)) = s*(q/y-r) := by
    unfold s q y
    field_simp
  rw [h]
  exact step768 hr hs hl hq hq' hy h₁ hp

theorem shift769 (hr : 1 < r) (ha : 0 < a) (ht : 0 ≤ t) :
    pot768 r ((b+t)/(a+t)) ≤ pot768 r (b/a) := by
  have hr₀ := zero_lt_one.trans hr
  have hat := add_pos_of_pos_of_nonneg ha ht
  unfold pot768
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) ?_ 2)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hr.le))
  refine max_le ?_ (le_max_right _ _)
  rcases le_total b a with h | h
  · refine le_trans ?_ (le_max_left _ _)
    apply mul_le_mul_of_nonneg_left _ hr₀.le
    apply sub_le_sub_left
    exact (div_le_div_iff₀ ha hat).mpr (by linarith only [mul_le_mul_of_nonneg_right h ht])
  · have h₀ : 1 ≤ (b+t)/(a+t) := (one_le_div hat).mpr (by linarith only [h])
    exact (mul_nonpos_of_nonneg_of_nonpos hr₀.le (sub_nonpos.mpr h₀)).trans (le_max_right _ _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ratio769
#print axioms Erdos366.Skeleton.Neutral.shift769
