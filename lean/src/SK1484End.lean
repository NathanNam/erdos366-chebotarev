import SK1483End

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


open Real Finset Erdos366.Register
set_option maxHeartbeats 4000000
set_option maxRecDepth 29000

variable {a b y Z h : ℝ} {M N : ℕ}

def cost1484 (w : ℝ) := 1/2 * log (w^2-1) + 2/(w-1) - 1/2

theorem subst1484 (ha : 0 < a) {w : ℝ} (hw : 1 < w) (he : w^2 = 1+4*a^2) :
    theta1481 a = 2/(w-1) - 1/2 ∧ log (2*a) + theta1481 a = cost1484 w := by
  have hp : 0 < w := by linarith
  have hq : 0 < w-1 := by linarith
  have hs : sqrt (4+(a⁻¹)^2) = w/a := by
    have hd : 4+(a⁻¹)^2 = (w/a)^2 := by
      rw [div_pow,he]
      field_simp
      ring
    rw [hd,sqrt_sq (div_pos hp ha).le]
  have ht : theta1481 a = 2/(w-1) - 1/2 := by
    rw [theta1481,hs]
    field_simp
    nlinarith only [he]
  have hl : w^2-1 = (2*a)^2 := by linarith
  rw [cost1484,ht,hl,log_pow]
  push_cast
  exact ⟨rfl,by ring⟩

def slope1484 (w : ℝ) := (w^2-3*w-2)/((w-1)^2*(w+1))

theorem deriv1484 {w : ℝ} (hw : 1 < w) :
    HasDerivAt cost1484 (slope1484 w) w := by
  have hp : 0 < w-1 := by linarith
  have hq : 0 < w+1 := by linarith
  have he : 0 < w^2-1 := by nlinarith
  have h := hasDerivAt_id' w
  have h₁ := (((h.pow 2).sub_const 1).log he.ne').const_mul (1/2:ℝ)
  have h₂ := (hasDerivAt_const w (2:ℝ)).div (h.sub_const 1) hp.ne'
  convert! ((h₁.add h₂).sub_const (1/2:ℝ)) using 1
  unfold slope1484
  norm_num
  rw [show w^2-1 = (w-1)*(w+1) by ring]
  field_simp
  ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cost1484
#print axioms Erdos366.Skeleton.Neutral.subst1484
#print axioms Erdos366.Skeleton.Neutral.slope1484
#print axioms Erdos366.Skeleton.Neutral.deriv1484
