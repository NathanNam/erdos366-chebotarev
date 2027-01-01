import SK740End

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


set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
variable {r z y s q : ℝ}

def force768 (r z : ℝ) := max (r * (1-z)) 0

def pot768 (r z : ℝ) := force768 r z ^ 2 / (2*(r-1))

theorem ceiling768 (hr : 1 < r) (hz : 1 ≤ r*z) :
    0 ≤ pot768 r z ∧ pot768 r z ≤ (r-1)/2 := by
  have h := sub_pos.mpr hr
  have ht : force768 r z ≤ r-1 := max_le (by linarith only [hz]) h.le
  refine ⟨div_nonneg (sq_nonneg _) (by positivity),?_⟩
  rw [pot768,div_le_iff₀ (by positivity)]
  have h₀ : 0 ≤ force768 r z := le_max_right _ _
  exact (pow_le_pow_left₀ h₀ ht 2).trans_eq (by ring)

theorem convex768 (hr : 1 < r) (hs : 0 < s) (hl : s < 1)
    (hq : 1 ≤ r*q) (hy : y = (1-s)*z + s*q) :
    pot768 r y - pot768 r z ≤ s*(r-1)/2 := by
  have h := sub_pos.mpr hr
  have hz : 0 ≤ force768 r z := le_max_right _ _
  have hu : force768 r y ≤ (1-s)*force768 r z + s*(r-1) := by
    refine max_le ?_ (add_nonneg (mul_nonneg (sub_nonneg.mpr hl.le) hz) (mul_nonneg hs.le h.le))
    have ha : r*(1-z) ≤ force768 r z := le_max_left _ _
    rw [hy]
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hl.le),
      mul_le_mul_of_nonneg_left hq hs.le]
  rw [pot768,pot768,← sub_div,div_le_iff₀ (by positivity)]
  have hv : 0 ≤ force768 r y := le_max_right _ _
  linarith only [pow_le_pow_left₀ hv hu 2,
    mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hl.le)) (sq_nonneg (force768 r z - (r-1))),
    mul_nonneg hs.le (sq_nonneg (force768 r z))]

theorem rise768 (hr : 1 < r) (hs : 0 < s)
    (hy : y = (1-s)*z + s*q) (hz : z < y) (h₁ : y ≤ 1)
    (hq : q ≤ r) (hl : 1 ≤ r*y) (hp : 0 < y) :
    s*(q/y-r) < pot768 r z - pot768 r y := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have ha : 0 < r-z := sub_pos.mpr ((hz.trans_le h₁).trans hr)
  have hb := sub_pos.mpr hr
  have hc : r*y ≥ z := (hz.le.trans h₁).trans hl
  have hd : r-1 ≤ r*(y*(r-z)) := by
    linarith only [mul_le_mul_of_nonneg_right hl ha.le,hz,h₁]
  calc
    _ ≤ (y-z)*r*(1-y)/(y*(r-z)) := by
      have hxy : y-z = s*(q-z) := by rw [hy]; ring
      rw [hxy]
      field_simp
      linarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hc)]
    _ ≤ (y-z)*r^2*(1-y)/(r-1) := by
      rw [div_le_div_iff₀ (by positivity) hb]
      linarith only [mul_le_mul_of_nonneg_left hd
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr hz.le) hr₀.le) (sub_nonneg.mpr h₁))]
    _ < _ := by
      rw [pot768,pot768,force768,force768,
        max_eq_left (mul_nonneg hr₀.le (sub_nonneg.mpr (hz.le.trans h₁))),
        max_eq_left (mul_nonneg hr₀.le (sub_nonneg.mpr h₁))]
      field_simp
      nlinarith only [sq_pos_of_pos (sub_pos.mpr hz),mul_pos (sq_pos_of_pos hr₀) (sq_pos_of_pos (sub_pos.mpr hz))]

theorem step768 (hr : 1 < r) (hs : 0 < s) (hl : s < 1)
    (hq : 1 ≤ r*q) (hq' : q ≤ r) (hy : y = (1-s)*z + s*q)
    (h₁ : 1 ≤ r*y) (hp : 0 < y) :
    s*(q/y-r) < pot768 r z - pot768 r y := by
  rcases lt_or_ge z y with h | h
  · rcases le_or_gt y 1 with h' | h'
    · exact rise768 hr hs hy h h' hq' h₁ hp
    have hy' : pot768 r y = 0 := by
      have he : r * (1-y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        (zero_lt_one.trans hr).le (sub_nonpos.mpr h'.le)
      simp [pot768,force768,max_eq_right he]
    rw [hy',sub_zero]
    have hc : q/y < r := (div_lt_iff₀ hp).mpr (hq'.trans_lt
      (lt_mul_of_one_lt_right (zero_lt_one.trans hr) h'))
    have hz : 0 ≤ pot768 r z := div_nonneg (sq_nonneg _) (by linarith only [hr])
    exact (mul_neg_of_pos_of_neg hs (sub_neg.mpr hc)).trans_le hz
  · have hqa : q ≤ y := le_of_mul_le_mul_left (by
      linarith only [hy,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hl.le)]) hs
    have hq₁ : q/y ≤ 1 := (div_le_one hp).mpr hqa
    linarith only [convex768 hr hs hl hq hy,mul_le_mul_of_nonneg_left hq₁ hs.le,
      mul_pos hs (sub_pos.mpr hr)]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.force768
#print axioms Erdos366.Skeleton.Neutral.pot768
#print axioms Erdos366.Skeleton.Neutral.ceiling768
#print axioms Erdos366.Skeleton.Neutral.convex768
#print axioms Erdos366.Skeleton.Neutral.rise768
#print axioms Erdos366.Skeleton.Neutral.step768
