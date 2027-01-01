import SK292Node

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


open Matrix Erdos366.Change
open scoped Matrix.Norms.L2Operator
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 7800000

/-- Exact incoming contribution for one pair. All conjugates are on
the fixed local data. -/
def extra292 (c x u v h k : ℂ) : ℂ :=
  ((star h-c*k)*u + (star k-c*h)*v +
    (x*(star h-c*k)*(star k-c*h) - c*u*v)) / (1+c*x)

theorem score292 (c x u v h k : ℂ) (hd : 1+c*x ≠ 0) :
    increment (swap292 c) (swap292 x) ![u,v] ![h,k] =
      increment (swap292 c) 0 0 ![h,k] + 2 * extra292 c x u v h k := by
  rw [Erdos366.Change.increment,shift292,denom292,inv292 hd,increment_zero]
  simp [swap292,diag292,dotProduct,Fin.sum_univ_two,extra292,div_eq_mul_inv]
  linear_combination -2 * (starRingEnd ℂ h*u+starRingEnd ℂ k*v+x*starRingEnd ℂ h*starRingEnd ℂ k+c*h*k) * (mul_inv_cancel₀ hd)

theorem turn292 (c x u v h k z : ℂ) :
    extra292 c (z^2*x) (z*u) (z*v) h k =
      (z*((star h-c*k)*u + (star k-c*h)*v) +
       z^2*(x*(star h-c*k)*(star k-c*h) - c*u*v)) / (1 - (-c*x)*z^2) := by
  unfold extra292
  congr 1 <;> ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extra292
#print axioms Erdos366.Skeleton.Neutral.score292
#print axioms Erdos366.Skeleton.Neutral.turn292
