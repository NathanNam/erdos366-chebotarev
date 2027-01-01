import SK1426End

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


open InnerProductSpace Module Matrix Finset
open scoped ComplexConjugate Matrix
set_option maxHeartbeats 2800000
variable {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ)

open Real
variable [DecidableEq ι] (x : ι → ℝ) (hx : Function.Injective x)
    (h : ∀ i j, A i j ≠ 0 → x j ≤ x i)
    (hd : ∀ i, 0 < (A i i).re ∧ (A i i).im = 0)

include hx h in
theorem det1427 : A.det = ∏ i, A i i := by
  let : LinearOrder ι := LinearOrder.lift' x hx
  have ht : A.IsLowerTriangular := by
    intro i j hij
    exact by_contra fun hn => (not_le_of_gt (show x i < x j from hij)) (h _ _ hn)
  exact Matrix.det_of_isLowerTriangular A ht

include hx h hd in
theorem volume1427 :
    Real.log ‖(Aᴴ * A).det‖ = 2 * ∑ i, Real.log (A i i).re := by
  have hd' (i : ι) : ‖A i i‖ = (A i i).re := by
    calc
      _ = ‖((A i i).re : ℂ)‖ := congrArg norm (show A i i = ((A i i).re : ℂ) from Complex.ext rfl (hd i).2)
      _ = _ := by rw [Complex.norm_real,Real.norm_of_nonneg (hd i).1.le]
  have hp : 0 < ∏ i, (A i i).re := prod_pos fun i _ => (hd i).1
  rw [det_mul,det_conjTranspose,norm_mul,norm_star,det1427 A x hx h,norm_prod]
  simp only [hd']
  rw [Real.log_mul hp.ne' hp.ne',Real.log_prod (fun i _ => (hd i).1.ne'),two_mul]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.det1427
#print axioms Erdos366.Skeleton.Neutral.volume1427
