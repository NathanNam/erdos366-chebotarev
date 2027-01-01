import SK183BandCells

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


open Erdos366.Skeleton.ShortRows

/-- Clipping also works when the two cutoff levels are reversed.
In that case it is constant. -/
def clip224 (a b z : ℝ) := min a (max b z)

theorem clipDiff224 (a b : ℝ) {z w : ℝ} (hw : w ≤ z) :
    clip224 a b z - clip224 a b w ≤ z - w := by
  have hm : max b z - max b w ≤ z - w := by
    rcases le_total b z with h|h
    · rw [max_eq_right h]
      exact sub_le_sub_left (le_max_right _ _) _
    · rw [max_eq_left h,max_eq_left (hw.trans h),sub_self]
      exact sub_nonneg.mpr hw
  unfold clip224
  rcases le_total a (max b w) with h|h
  · rw [min_eq_left h,min_eq_left (h.trans (max_le_max le_rfl hw)),sub_self]
    exact sub_nonneg.mpr hw
  · rw [min_eq_right h]
    exact (sub_le_sub_right (min_le_right _ _) _).trans hm

/-- A positive drop forces the whole band into the chosen cell.
Thus no rounding of the two endpoints is needed. -/
theorem clipStep224 {a b z ρ : ℝ} (hz : 0 ≤ z) (hr : 1 < ρ)
    (P : Prop) [Decidable P] (hP : b ≤ z → z/ρ ≤ a → P) :
    clip224 a b z - clip224 a b (z/ρ) ≤ (1-1/ρ)*(if P then z else 0) := by
  have hw := div_le_self hz hr.le
  by_cases h : P
  · rw [ite_eq_left h]
    exact (clipDiff224 a b hw).trans_eq (by ring)
  rw [ite_eq_right h,mul_zero,sub_nonpos]
  unfold clip224
  by_cases hb : b ≤ z
  · have ha : a ≤ z/ρ := le_of_not_ge fun he => h (hP hb he)
    rw [min_eq_left (ha.trans (le_max_right b _))]
    exact min_le_left _ _
  have h' := le_of_not_ge hb
  rw [max_eq_left h',max_eq_left (hw.trans h')]

theorem clipBand224 (D : Mesh) {m : ℕ} (hm : m < D.N) {ρ s : ℝ}
    (hr : 1 < ρ) (hs : 0 < s) (p : Nat.Primes) :
    clip224 (1/(ρ*D.z m)) (ρ/D.z (m+1)) (p.val/s) -
      clip224 (1/(ρ*D.z m)) (ρ/D.z (m+1)) (p.val/s/ρ) ≤
      (1-1/ρ)*(if resonant D s ρ p m then (p.val:ℝ)/s else 0) := by
  have hρ := zero_lt_one.trans hr
  refine clipStep224 (div_nonneg (Nat.cast_nonneg _) hs.le) hr _ ?_
  intro hl hu
  apply (resonantIcc183 D s ρ p hm).mpr
  have hx := bandPos183 D hm.le
  have hy := bandPos183 D hm
  refine ⟨?_,?_⟩
  · rw [div_le_div_iff₀ hy hs] at hl
    exact (div_le_iff₀ hy).mpr hl
  · rw [div_div] at hu
    rw [le_div_iff₀ hx]
    refine le_of_mul_le_mul_left ?_ hρ
    rw [div_le_div_iff₀ (mul_pos hs hρ) (mul_pos hρ hx)] at hu
    linarith only [hu]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.clip224
#print axioms Erdos366.Skeleton.Neutral.clipDiff224
#print axioms Erdos366.Skeleton.Neutral.clipStep224
#print axioms Erdos366.Skeleton.Neutral.clipBand224
