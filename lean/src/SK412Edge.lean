import SK410End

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
variable {A K : Type} [CommRing A] [Field K] (v : AbsoluteValue K ℝ)
  (φ : A →+* K) {R : ℝ}
set_option maxHeartbeats 6200000

theorem edge412 (hR : 1 ≤ R) {r s t : Aˣ} {e : A}
    (hr : v (φ (↑r⁻¹:A)) ≤ R) (ht : v (φ (↑t⁻¹:A)) ≤ R)
    (hs : v (φ (s:A)) ≤ R) :
    v (φ (normal381 r t (e*(s:A)))) ≤ v (φ e)*R^3 := by
  have hr' := zero_le_one.trans hR
  have hx := v.nonneg (φ (↑r⁻¹:A))
  have hy := v.nonneg (φ (↑t⁻¹:A))
  have hz := v.nonneg (φ (s:A))
  have he := v.nonneg (φ e)
  rw [normal381,mul_inv_rev,Units.val_mul]
  simp only [map_mul]
  calc
    _ ≤ R*R*(v (φ e)*R) := by gcongr
    _ = v (φ e)*R^3 := by ring

theorem small412 (hv : IsNonarchimedean v) {D e p : K} (hR : 1 ≤ R)
    (hp : v p ≤ v e * R^3) (hm : max 1 (v D) * v e * R^11 < 1) :
    v p*R < 1 ∧ v ((1-D)*p)*R < 1 ∧ v (1-D)*v e*R^11 < 1 := by
  have ht := le_max_left (1:ℝ) (v D)
  have hd : v (1-D) ≤ max 1 (v D) := by
    rw [sub_eq_add_neg]
    exact (hv _ _).trans (by rw [map_one,v.map_neg])
  have hr := zero_le_one.trans hR
  have ht' := zero_le_one.trans ht
  have he := v.nonneg e
  have hp' := v.nonneg p
  have ha : max 1 (v D) * v p * R < 1 := by
    calc
      _ ≤ max 1 (v D) * (v e * R^3) * R := by gcongr
      _ = max 1 (v D) * v e * R^4 := by ring
      _ ≤ max 1 (v D) * v e * R^11 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide : 4 ≤ 11))
          (mul_nonneg ht' he)
      _ < 1 := hm
  refine ⟨(mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp' ht) hr).trans_lt ha,?_,?_⟩
  · rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hp') hr).trans_lt ha
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd he)
      (pow_nonneg hr 11)).trans_lt hm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.edge412
#print axioms Erdos366.Skeleton.Neutral.small412
