import SK1115End
import SK250Markers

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


open MvPolynomial Erdos366.Hermite
set_option maxHeartbeats 1700000
set_option maxRecDepth 42000
variable {D F ν : Type} [Fintype D] [Field F] [Algebra ℚ F] {n : ℕ}
    (p : D → Fin (n+1) → ν) (b : ℕ)
    (Y : D → MvPolynomial (Option ν) F) (Z : Matrix D D (MvPolynomial ν F))
    (k : D → Fin (n+1))

open Real PowerPrice
variable (m : D → ℝ) (α : ℝ) (z : Option ν → ℂ)
    (hb : 0 < b) (hm : ∀ i, 0 < m i)
    (hz : ∀ i j, ‖z (some (p i j))‖ = exp (-(b:ℝ) * pen (m i * exp (-2*α)) b j.val))

include hb hm hz in
theorem weight1121 :
    ‖∏ i, marker1102 p (z ∘ some) i (k i)‖ =
      exp (-(b:ℝ) * ∑ i, penalty (-log (m i * exp (-2*α))/2) ((k i).val / (b:ℝ))) := by
  rw [norm_prod,Finset.mul_sum,exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pen250 _ _ _ hb (mul_pos (hm i) (exp_pos _)),marker1102]
  split
  · rename_i h
    simp [h]
  exact hz i (k i)

include hb hm hz in
theorem norm1121 (σ : F →+* ℂ) :
    ‖eval₂Hom σ z (block1115 p b Y Z k)‖ =
      exp (-(b:ℝ) * ∑ i, penalty (-log (m i * exp (-2*α))/2) ((k i).val / (b:ℝ))) *
        ‖hermite b (eval₂Hom σ z ∘ Y)
          ((1 - z none) • Z.map (eval₂Hom σ (z ∘ some))) (order1115 k)‖ := by
  rw [evaluate1115,hermiteR_complex,norm_mul,weight1121 _ _ _ _ _ _ hb hm hz]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.weight1121
#print axioms Erdos366.Skeleton.Neutral.norm1121
