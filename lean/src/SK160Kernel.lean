import SK159End
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

open Real
/-- Reciprocal endpoints after multiplication by a fixed positive scale. -/
def recCell (s a b : ℝ) : ℝ × ℝ := (s * (1/b), s * (1/a))

def linCost (r : ℝ) : ℝ := (1 - Real.eulerMascheroniConstant) * r + Spectral93.F r

def mirror (D : ℝ × ℝ) : ℝ × ℝ := (-D.2,-D.1)

/-- Restoring the omitted self interaction makes the single-cell term an
endpoint difference, so it can telescope even for an adjacent refinement. -/
theorem rawSelf (D : ℝ × ℝ) (h : D.1 ≤ D.2) :
    rawOne D = linCost D.2 - linCost D.1 - rawBetween D D / 2 := by
  have he : |D.1 - D.2| = D.2 - D.1 := by rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  simp [rawOne,linCost,Spectral93.F,rawBetween,he,abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem rawSymm (D F : ℝ × ℝ) : rawBetween D F = rawBetween F D := by
  simp only [rawBetween,abs_sub_comm F.2 D.1,abs_sub_comm F.2 D.2,
    abs_sub_comm F.1 D.1,abs_sub_comm F.1 D.2]
  ring

private theorem logScale {s : ℝ} (hs : 0 < s) (a : ℝ) :
    Spectral93.F (s*a) = s * Spectral93.F a + s*a * Real.log s := by
  by_cases h : a = 0
  · simp [h,Spectral93.F]
  rw [Spectral93.F, Spectral93.F, Real.log_mul hs.ne' h]
  ring

theorem oneScale {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    rawOne (s*a,s*b) = s * rawOne (a,b) := by
  change (1 - Real.eulerMascheroniConstant) * (s*b-s*a) +
    Spectral93.F (s*b) - Spectral93.F (s*a) - Spectral93.F (s*b-s*a) =
    s * ((1 - Real.eulerMascheroniConstant) * (b-a) +
    Spectral93.F b - Spectral93.F a - Spectral93.F (b-a))
  rw [← mul_sub, logScale hs, logScale hs, logScale hs]
  ring

/-- The antiderivative formula holds also when two intervals touch. -/
theorem betweenScale {s x y a b : ℝ} (hs : 0 < s) (hxy : x ≤ y) (hya : y ≤ a)
    (hab : a ≤ b) :
    rawBetween (s*x,s*y) (s*a,s*b) =
    s * (Spectral93.F (b-x) - Spectral93.F (a-x) - Spectral93.F (b-y) + Spectral93.F (a-y)) := by
  have xa := mul_le_mul_of_nonneg_left (hxy.trans hya) hs.le
  have ya := mul_le_mul_of_nonneg_left hya hs.le
  have xb := mul_le_mul_of_nonneg_left (hxy.trans (hya.trans hab)) hs.le
  have yb := mul_le_mul_of_nonneg_left (hya.trans hab) hs.le
  simp only [rawBetween,abs_of_nonneg (sub_nonneg.mpr xa),abs_of_nonneg (sub_nonneg.mpr ya),
    abs_of_nonneg (sub_nonneg.mpr xb),abs_of_nonneg (sub_nonneg.mpr yb)]
  change Spectral93.F (s*b-s*x) - Spectral93.F (s*b-s*y) -
    Spectral93.F (s*a-s*x) + Spectral93.F (s*a-s*y) = _
  simp only [← mul_sub,logScale hs]
  ring

theorem mirrorScale {s x y a b : ℝ} (hs : 0 < s) (hx : 0 < x) (hxy : x ≤ y)
    (ha : 0 < a) (hab : a ≤ b) :
    rawBetween (s*x,s*y) (mirror (s*a,s*b)) = s *
      (Spectral93.F (y+b) - Spectral93.F (x+b) - Spectral93.F (y+a) + Spectral93.F (x+a)) := by
  simp only [mirror,← mul_neg]
  rw [rawSymm,betweenScale hs (neg_le_neg hab) (by linarith) hxy]
  simp only [sub_neg_eq_add]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.recCell
#print axioms Erdos366.Skeleton.Neutral.linCost
#print axioms Erdos366.Skeleton.Neutral.mirror
#print axioms Erdos366.Skeleton.Neutral.rawSelf
#print axioms Erdos366.Skeleton.Neutral.rawSymm
#print axioms Erdos366.Skeleton.Neutral.oneScale
#print axioms Erdos366.Skeleton.Neutral.betweenScale
#print axioms Erdos366.Skeleton.Neutral.mirrorScale
