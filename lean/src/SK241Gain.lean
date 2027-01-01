import SK175Cross
import SK147Portal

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

/-- The tangent inequality, written with positive arguments. -/
theorem tangent241 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  rw [← log_div hy.ne' hx.ne']
  exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le).trans_eq
    (by rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one])

/-- The extra log cost x log(1+δ/x) increases with x. Apply the tangent
inequality twice, splitting y into x and y-x. -/
theorem variation241 {x y δ : ℝ} (hx : 0 < x) (hxy : x < y) (hδ : 0 < δ) :
    x * (log (x+δ) - log x) ≤ y * (log (y+δ) - log y) := by
  have hy := hx.trans hxy
  have ht := sub_pos.mpr hxy
  let q := y / (y+δ)
  have hq : 0 < q := div_pos hy (add_pos hy hδ)
  have a := tangent241 hx (mul_pos (add_pos hx hδ) hq)
  have b := tangent241 ht (mul_pos ht hq)
  have e : (x+δ)*q + (y-x)*q = y := by
    rw [← add_mul, show x+δ+(y-x) = y+δ by ring]
    exact mul_div_cancel₀ _ (add_pos hy hδ).ne'
  have eq : log q = log y - log (y+δ) := log_div hy.ne' (add_pos hy hδ).ne'
  rw [log_mul (add_pos hx hδ).ne' hq.ne', eq] at a
  rw [log_mul ht.ne' hq.ne', eq] at b
  linarith only [a,b,e]

/-- Reflect the second reciprocal interval and translate the two
intervals until one endpoint is zero. -/
theorem cross241 {m n h : ℝ} (hm : 0 < m) (hn : 0 < n) (hh : 0 < h) :
    rawBetween (h,h+m) (-n,0) =
      (h+m+n)*log (h+m+n) + h*log h - (h+m)*log (h+m) - (h+n)*log (h+n) := by
  simp only [rawBetween, zero_sub, show -n-h = -(h+n) by ring,
    show -n-(h+m) = -(h+m+n) by ring, abs_neg, abs_of_pos hh,
    abs_of_pos (add_pos hh hm), abs_of_pos (add_pos hh hn),
    abs_of_pos (add_pos (add_pos hh hm) hn)]
  ring

/-- The additional radius squares are set using the inflated gap z,
while the weights in the log price retain the original gap h. -/
theorem price241 {m n h z : ℝ} (hm : 0 < m) (hn : 0 < n) (hz : 0 < z) :
    m*log ((z+m+n)/(z+m)) + n*log ((z+m+n)/(z+n)) +
      h*log (z*(z+m+n)/((z+m)*(z+n))) =
      (h+m+n)*log (z+m+n) + h*log z - (h+m)*log (z+m) - (h+n)*log (z+n) := by
  have ha := add_pos hz hm
  have hb := add_pos hz hn
  have hr := add_pos ha hn
  rw [log_div hr.ne' ha.ne', log_div hr.ne' hb.ne',
    log_div (mul_pos hz hr).ne' (mul_pos ha hb).ne', log_mul hz.ne' hr.ne',
    log_mul ha.ne' hb.ne']
  ring

theorem gainExact241 {m n h : ℝ} (hm : 0 < m) (hn : 0 < n) (hh : 0 < h) :
    let R := h + m + n
    let A := R/(h+m)
    let B := R/(h+n)
    let d := h*R/((h+m)*(h+n))
    rawBetween (h,h+m) (-n,0) / 2 =
      (m * Real.log A + n * Real.log B + h * Real.log d) / 2 := by
  dsimp only
  rw [cross241 hm hn hh, price241 hm hn hh]

/-- With positive inflation δ, the loss relative to half of the
conjugate cross term is at most δ/2, uniformly in the widths. -/
theorem gain241 {m n h δ : ℝ} (hm : 0 < m) (hn : 0 < n) (hh : 0 < h) (hδ : 0 < δ) :
    let z := h + δ
    let R := z + m + n
    let A := R/(z+m)
    let B := R/(z+n)
    let d := z*R/((z+m)*(z+n))
    rawBetween (h,h+m) (-n,0) / 2 ≤
      (m * Real.log A + n * Real.log B + h * Real.log d) / 2 + δ / 2 := by
  dsimp only
  rw [cross241 hm hn hh, price241 hm hn (add_pos hh hδ)]
  have a := variation241 (add_pos hh hm) (lt_add_of_pos_right (h+m) hn) hδ
  have b := tangent241 (add_pos hh hn) (add_pos (add_pos hh hn) hδ)
  have c := mul_le_mul_of_nonneg_left (log_le_log hh (le_add_of_nonneg_right hδ.le)) hh.le
  rw [show h+m+δ = h+δ+m by ring, show h+m+n+δ = h+δ+m+n by ring] at a
  rw [show h+n+δ = h+δ+n by ring] at b
  linarith only [a,b,c]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tangent241
#print axioms Erdos366.Skeleton.Neutral.variation241
#print axioms Erdos366.Skeleton.Neutral.cross241
#print axioms Erdos366.Skeleton.Neutral.price241
#print axioms Erdos366.Skeleton.Neutral.gainExact241
#print axioms Erdos366.Skeleton.Neutral.gain241
