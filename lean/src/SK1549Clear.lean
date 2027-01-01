import SK1531End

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


open Matrix Finset
set_option maxHeartbeats 5700000

omit [NumberField E] [IsGalois ℚ E] in
theorem cramer1549 {k : ℕ}
    (A : Matrix (Fin k) (Fin k) (𝓞 E)) (b : Fin k → 𝓞 E) (z : Fin k → E)
    (hz : ∀ j, (∑ i, z i * (A i j : E)) = (b j : E)) :
    ∃ w : Fin k → 𝓞 E, ∀ i, (w i : E) = (A.det : E)*z i := by
  refine ⟨fun i => ∑ j, b j * A.adjugate j i,fun i => ?_⟩
  have had (l : Fin k) :
      (∑ j, (A l j:E) * (A.adjugate j i:E)) = if l = i then (A.det:E) else 0 := by
    have h := congrArg (fun D : Matrix (Fin k) (Fin k) (𝓞 E) => (D l i : E))
      (Matrix.mul_adjugate A)
    simpa only [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
      RingOfIntegers.coe_eq_algebraMap,map_sum,map_mul,apply_ite (algebraMap (𝓞 E) E),
      map_one,map_zero,mul_ite,mul_one,mul_zero] using h
  simp only [RingOfIntegers.coe_eq_algebraMap] at had hz
  simp only [RingOfIntegers.coe_eq_algebraMap,map_sum,map_mul,← hz,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,had]
  simp [mul_comm]

omit [NumberField E] [IsGalois ℚ E] in
theorem clearRows1549 {k : ℕ} {J : Type}
    (W : Fin k → J → 𝓞 E) (y : J → 𝓞 E) (h : Fin k → J) (z : Fin k → E)
    (hz : ∀ c, (∑ i, z i * (W i c : E)) = (y c : E)) :
    ∃ w : Fin k → 𝓞 E, ∀ c,
      (∑ i, w i * W i c) = (Matrix.of fun i l => W i (h l)).det * y c := by
  let A := Matrix.of fun i l => W i (h l)
  obtain ⟨w,hw⟩ := cramer1549 A (fun j => y (h j)) z (fun j => hz (h j))
  refine ⟨w,fun c => ?_⟩
  apply Subtype.ext
  change ((∑ i, w i * W i c : 𝓞 E):E) = ((A.det * y c : 𝓞 E):E)
  simp only [RingOfIntegers.coe_eq_algebraMap] at hw hz
  simp only [map_sum,map_mul,hw,mul_assoc,← mul_sum,hz]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cramer1549
#print axioms Erdos366.Skeleton.Neutral.clearRows1549
