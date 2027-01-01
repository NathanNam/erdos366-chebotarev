import SK483End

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

theorem exact601 {m n z y : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hz : 0 < z) (hy : 0 < y) (x : ℂ) :
    slot483 m n z y x ≤ (m+n)/2 * ((‖x‖^2+1)/y^2) + (m*n/z)/y^2 := by
  have he := match483 hm hn hz hy (z/2) x
  dsimp only at he
  let e := (m*upper481 m n z+n*lower481 m n z)*((‖x‖^2+1)/y^2) + z/2*height481 m n z
  have hv := variance244 (s:=‖x‖^2) (y:=y) (e:=e) hm hn (half_pos hz) (half_pos hz)
  dsimp only at hv
  rw [add_halves] at hv
  have h := he.le.trans (hv le_rfl)
  rw [mul_div_assoc 2 (m*n/z)] at h
  linarith only [h]

theorem room601 {m n z y : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hz : 0 < z) (hy : 1 ≤ y)
    (hr : 4*m*n ≤ 3*(m+n)*z*y) :
    (m*n/z)/y^2 < (m+n)/2 * Real.log (1+jointConstant/y) := by
  have hy' := zero_lt_one.trans_le hy
  have ht := mul_lt_mul_of_pos_left (allowance241 y hy)
    (show 0 < 2*(m+n)*z*y by positivity)
  rw [div_lt_iff₀ (pow_pos hy' 2), div_lt_iff₀ hz]
  linarith only [hr,ht]

theorem price601 {q t m n y : ℝ} (hq : 0 < q) (ht : 0 < t) (hm : 0 < m)
    (hn : 0 < n) (hy : 1 ≤ y) (hr : 4*m*n ≤ 3*(m+n)*(q+t)*y) (x : ℂ) :
    let z := q+t
    slot483 m n z y x <
      (m+n)/2 * ((‖x‖^2+1)/y^2) +
      (m*Real.log (upper481 m n z) + n*Real.log (lower481 m n z) +
        (q+t)*Real.log (height481 m n z))/2 + extra387 (q+m) (t+n) q t y := by
  have hz := add_pos hq ht
  have h := exact601 hm hn hz (zero_lt_one.trans_le hy) x
  have ha := room601 hm hn hz hy hr
  dsimp only
  rw [extra387,add_sub_cancel_left,add_sub_cancel_left,reflect241,gainExact241 hm hn hz]
  unfold upper481 lower481 height481
  linarith only [h,ha]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.exact601
#print axioms Erdos366.Skeleton.Neutral.room601
#print axioms Erdos366.Skeleton.Neutral.price601
