import SK506End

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


open WindowPrice Finset PowerPrice
variable {K X J : Type} [Field K] {E₀ : Env X} {N : ℕ}
    (P Q : Mux K E₀ J (Fin 2) N) (y : Fin N → ℝ)
set_option maxHeartbeats 1300000

theorem scale552 {c : ℝ} (hc : 0 < c) (m n z : ℝ) :
    parameter481 (c*m) (c*n) (c*z) = parameter481 m n z := by
  have e (u : ℝ) : c^2 * u / (c^2 * ((z+m)*(z+n))) = u / ((z+m)*(z+n)) :=
    mul_div_mul_left _ _ (pow_ne_zero _ hc.ne')
  have h : (c*z+c*m)*(c*z+c*n) = c^2 * ((z+m)*(z+n)) := by ring
  unfold parameter481 coupling481 height481
  rw [h,show c*m*(c*n) = c^2*(m*n) by ring,
    show c*z*(c*z+c*m+c*n) = c^2*(z*(z+m+n)) by ring,e,e]

theorem flip552 (m n z : ℝ) : parameter481 m n z = parameter481 n m z := by
  unfold parameter481 coupling481 height481
  rw [mul_comm m n,mul_comm (z+m) (z+n),add_right_comm z m n]

theorem pulse552 (b : Prop) {c : ℝ} (hc : 0 < c)
    (hw : ∀ i, P.weight i = c * Q.weight i)
    (hr : ∀ i, Sensor.ratio (P.base i) = Sensor.ratio (Q.base i)) :
    (pick506 P y b).2 = (pick506 Q y b).2 := by
  by_cases h : b
  · simp only [pick506,ite_eq_left h,frame485]
    have hf (i j) : fund484 P i j = c * fund484 Q i j := by
      rw [fund484,fund484,hw,hr,mul_assoc]
    have hs (i j) : spent484 P i j = c * spent484 Q i j := by
      rw [split484,split484,hf,hf,mul_sub]
    have hg (j) : gap485 P y j = c * gap485 Q y j := by
      rw [gap485,gap485,hf,hf,hs,hs]
      ring
    funext j
    rw [hs,hs,hg,scale552 hc]
  · simp only [pick506,ite_eq_right h,flat505]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scale552
#print axioms Erdos366.Skeleton.Neutral.flip552
#print axioms Erdos366.Skeleton.Neutral.pulse552
