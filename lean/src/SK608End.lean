import SK602End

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


open WindowPrice Finset
set_option maxHeartbeats 2500000

theorem ratio608 (a b r y : ℝ) (hr : r < 1) (hy : 1 - r ≤ 3*r*y) :
    4*(a-a*r)*(b-b*r) ≤ 3*((a-a*r)+(b-b*r))*(a*r+b*r)*y := by
  have e : 4*a*b ≤ (a+b)^2 := by nlinarith only [sq_nonneg (a-b)]
  calc
    _ = 4*a*b*(1-r)^2 := by ring
    _ ≤ (a+b)^2*(1-r)^2 := mul_le_mul_of_nonneg_right e (sq_nonneg _)
    _ = (a+b)^2*(1-r)*(1-r) := by ring
    _ ≤ (a+b)^2*(1-r)*(3*r*y) :=
      mul_le_mul_of_nonneg_left hy (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hr.le))
    _ = _ := by ring

variable {K X J : Type} [Field K] {E₀ : Env X} {N : ℕ} (P : Mux K E₀ J (Fin 2) N)

theorem step608 {r y : ℝ} (he : ∀ i, Sensor.ratio (P.base i) = r)
    (hy : 1 - r ≤ 3*r*y) (j : Fin N) :
    4*spent484 P 0 j*spent484 P 1 j ≤
      3*(spent484 P 0 j+spent484 P 1 j)*gap602 P j*y := by
  have hr : r < 1 := (he 0).symm.trans_lt (Sensor.ratio_lt _)
  have h (i : Fin 2) : fund484 P i j.succ = fund484 P i j.castSucc*r := by
    rw [fund484,fund484,he,Fin.val_succ,Fin.val_castSucc,pow_succ,mul_assoc]
  simp only [split484,gap602,h]
  exact ratio608 _ _ _ _ hr hy

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ratio608
#print axioms Erdos366.Skeleton.Neutral.step608
