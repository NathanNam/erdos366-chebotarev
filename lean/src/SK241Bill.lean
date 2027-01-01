import SK241Balance
import SK241Gain
import SK241Allowance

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



theorem room241 {m n h y : ℝ} (hm : 0 < m) (hn : 0 < n) (hh : 0 < h)
    (hy : 1 ≤ y) :
    let δ := (m+n)/(2*y)
    m*n/(h+δ)/y^2 + δ/2 < (m+n)/2 * Real.log (1+jointConstant/y) := by
  intro δ
  have hp := zero_lt_one.trans_le hy
  have hd : 0 < δ := div_pos (add_pos hm hn) (by positivity)
  have hr : m*n/(h+δ)/y^2 ≤ δ := by
    rw [div_le_iff₀ (by positivity : 0 < y^2),div_le_iff₀ (add_pos hh hd)]
    calc
      _ ≤ δ * y^2 * δ := by
        unfold δ
        field_simp
        nlinarith only [sq_nonneg (m-n)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hh.le) (by positivity)
  refine lt_of_le_of_lt (add_le_add hr (le_refl (δ/2))) ?_
  have he := mul_lt_mul_of_pos_left (allowance241 y hy) hd
  have eq : δ * (y * Real.log (1+jointConstant/y)) =
      (m+n)/2 * Real.log (1+jointConstant/y) := by
    unfold δ
    field_simp
  rw [eq] at he
  linarith only [he]

/-- Finite RMS, one matched conjugate pair. Q denotes the actual
averaged quadratic cost before the factor one half. -/
theorem bill241 {m n h y s Q : ℝ} (hm : 0 < m) (hn : 0 < n) (hh : 0 < h)
    (hy : 1 ≤ y) (hs : s + 1 ≤ y^2) :
    let δ := (m+n)/(2*y)
    let z := h + δ
    let R := z + m + n
    let A := R/(z+m)
    let B := R/(z+n)
    let d := z*R/((z+m)*(z+n))
    let b := m*n/((z+m)*(z+n))
    Q ≤ ((m*A+n*B)*((s+1)/y^2) + h*d - 2*(R*b*(s/y^2)))/(1-b) →
    Q/2 - (h+m+n)/2 + rawBetween (h,h+m) (-n,0)/2 -
        (m * Real.log A + n * Real.log B + h * Real.log d)/2 <
      (m+n)/2 * Real.log (1+jointConstant/y) := by
  intro δ z R A B d b hQ
  have hp := zero_lt_one.trans_le hy
  have hd : 0 < δ := div_pos (add_pos hm hn) (by positivity)
  have h₁ := variance241 (e := (m*A+n*B)*((s+1)/y^2) + h*d) hm hn hh hd hy hs le_rfl
  have h₂ := gain241 hm hn hh hd
  have h₃ := room241 hm hn hh hy
  have hv : Q ≤ h+m+n + 2*(m*n/z)/y^2 := hQ.trans h₁
  have hg : rawBetween (h,h+m) (-n,0) / 2 ≤
      (m * Real.log A + n * Real.log B + h * Real.log d) / 2 + δ / 2 := h₂
  have hr : m*n/z/y^2 + δ/2 < (m+n)/2 * Real.log (1+jointConstant/y) := h₃
  linear_combination hv / 2 + hg + hr

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.room241
#print axioms Erdos366.Skeleton.Neutral.bill241
