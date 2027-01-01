import OAI.NumberTheory.Beal.Angle
import OAI.NumberTheory.Beal.Cone.Geometry

namespace Erdos366.FreshGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open scoped Classical
open Filter OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Transcendence.Tensor

def strip (c w : ℝ) (p : 0 < w) : Sector := ⟨c-w, c+w, by linarith⟩

def axis (b : ℝ) : ℝ := b / Real.sqrt (1+b^2)

theorem center {w : ℝ} (p : 0 < w) : (strip 0 w p).mass = axis w := by
  rw [Sector.mass_eq]
  simp only [strip, zero_add, zero_sub, neg_sq, axis]
  ring

theorem mirror {d w : ℝ} (p : 0 < w) :
    (strip (-d) w p).mass = (strip d w p).mass := by
  rw [Sector.mass_eq, Sector.mass_eq]
  simp only [strip, show -d+w = -(d-w) by ring, show -d-w = -(d+w) by ring, neg_sq]
  ring

theorem axis_le {w : ℝ} (p : 0 < w) : axis w ≤ w :=
  div_le_self p.le (Real.one_le_sqrt.mpr (by nlinarith))

theorem cube {s d : ℝ} (hp : 0 < d) (hd : d ≤ 1/100) (hs : 0 ≤ s) (ht : s ≤ 2*d) :
    Real.sqrt (1+s^2)^3 ≤ 1+d := by
  let y := Real.sqrt (1+s^2)
  have hy : 1 ≤ y := Real.one_le_sqrt.mpr (by nlinarith)
  have eq : y^2 = 1+s^2 := Real.sq_sqrt (by positivity)
  have ey : y-1 ≤ 2*d^2 := by nlinarith [sq_nonneg (y-1)]
  have yl : y ≤ 2 := by nlinarith
  have k : y^2+y+1 ≤ 7 := by nlinarith
  change y^3 ≤ 1+d
  nlinarith [mul_le_mul_of_nonneg_left k (sub_nonneg.mpr hy)]

theorem width {w d : ℝ} (hp : 0 < d) (hd : d ≤ 1/100)
    (p : 0 < w) (hw : 2*w ≤ d) :
    (1-d)*w ≤ (strip d w p).mass ∧ (strip d w p).mass ≤ axis w := by
  obtain ⟨x, hx, e⟩ := (strip d w p).mass_mvt
  change d-w ≤ x ∧ x ≤ d+w at hx
  change (strip d w p).mass = (d+w-(d-w))/(2*Real.sqrt (1+x^2)^3) at e
  have h : w ≤ x := by linarith
  have hx0 := p.trans_le h
  have h1 := cube hp hd hx0.le (show x ≤ 2*d by linarith)
  have h2 : Real.sqrt (1+w^2) ≤ Real.sqrt (1+x^2)^3 :=
    (Real.sqrt_le_sqrt (by nlinarith : 1+w^2 ≤ 1+x^2)).trans
      (pow_le_pow_right₀ (Real.one_le_sqrt.mpr (by nlinarith)) (by decide : 1 ≤ 3) |>.trans' (le_of_eq (pow_one _).symm))
  rw [e, show d+w-(d-w)=2*w by ring, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine ⟨?_,div_le_div_of_nonneg_left p.le (by positivity) h2⟩
  rw [le_div_iff₀ (by positivity)]
  have pos : 0 ≤ (1-d)*w := mul_nonneg (by linarith) p.le
  exact (mul_le_mul_of_nonneg_left h1 pos).trans (by nlinarith [mul_nonneg (sq_nonneg d) p.le])

end
end Erdos366.FreshGate
