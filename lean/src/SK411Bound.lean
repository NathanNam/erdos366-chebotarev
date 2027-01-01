import SK408End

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


open Finset
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)
set_option maxHeartbeats 7500000

theorem bound411 {r t g B d e f p q x D : K} {R : ℝ} (hR : 1 ≤ R)
    (he : e ≠ 0) (hr : v r ≤ R) (ht : v t ≤ R) (hB : v B ≤ R) (hd : v d⁻¹ ≤ R)
    (hp : v p ≤ v e * R^3) (hq : v q ≤ v f * R^3) (hx : v x ≤ R)
    (hg : v g ≤ v (1-D) * v (p*q*x))
    (hsmall : v (1-D) * v f * R^11 < 1) :
    v (r*t*g*B*d⁻¹) < v e := by
  have hr' := zero_le_one.trans hR
  have he' := v.pos he
  have h₁ := v.nonneg (1-D)
  have h₂ := v.nonneg f
  have h₃ := v.nonneg x
  have h₄ := v.nonneg p
  have h₅ := v.nonneg q
  have h₆ := v.nonneg g
  have h₇ := v.nonneg t
  have h₈ := v.nonneg r
  have h₉ := v.nonneg B
  have h₀ := v.nonneg d⁻¹
  have hg' : v g ≤ v (1-D) * (v e*R^3 * (v f*R^3) * R) := by
    rw [map_mul,map_mul] at hg
    exact hg.trans (by gcongr)
  simp only [map_mul]
  calc
    _ ≤ R*R*(v (1-D)*(v e*R^3 * (v f*R^3)*R))*R*R := by gcongr
    _ = v e * (v (1-D)*v f*R^11) := by ring
    _ < v e := mul_lt_of_lt_one_right he' hsmall

def quotient411 (e u w z d r t g B : K) :=
  (r*t*g*B*d⁻¹) / (e*u*w*z)

theorem exact411 {e u w z d r t g B : K} (he : e ≠ 0) (hd : d ≠ 0)
    (hu : v u = 1) (hw : v w = 1) (hz : v z = 1)
    (hb : v (r*t*g*B*d⁻¹) < v e) :
    (e*u*w*z*d)*quotient411 e u w z d r t g B = r*t*g*B ∧
    v (quotient411 e u w z d r t g B) < 1 := by
  have ha : v (e*u*w*z) = v e := by simp only [map_mul,hu,hw,hz,mul_one]
  have ha' : e*u*w*z ≠ 0 := by
    intro h
    rw [h,map_zero] at ha
    exact (v.pos he).ne ha
  constructor
  · unfold quotient411
    rw [mul_comm _ d,mul_assoc,mul_div_cancel₀ _ ha']
    field_simp
  · rw [quotient411,map_div₀,ha]
    exact (div_lt_one (v.pos he)).mpr hb

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bound411
#print axioms Erdos366.Skeleton.Neutral.quotient411
#print axioms Erdos366.Skeleton.Neutral.exact411
