import SK1396End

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


open Matrix Finset Real Erdos366.Chain Erdos366.Noise
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 6400000
set_option maxRecDepth 50000
variable {I D X : Type} [Fintype D] [DecidableEq D] [Fintype X]
    (w : Link I D) {s : ℝ} (hs : 0 < s)

include hs

theorem charge1397 (u : X → D → ℂ) :
    charge746 (rescale1396 w hs) u = s * charge746 w u := by
  unfold charge746
  simp only [rescale1396,smul_mulVec,dotProduct_smul,trace_smul,smul_eq_mul,
    Complex.re_ofReal_mul, ← mul_sub, ← Finset.mul_sum,rmean]
  ring

theorem tax1397 (p q : D → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hl : ∀ i, 0 < (w.L i i).re) (hu : ∀ i, 0 < (w.U i i).re) :
    tax807 (fun i => s * p i) (fun i => s * q i) (rescale1396 w hs) =
      s * tax807 p q w := by
  rw [tax807,tax807,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h := sqrt_pos.mpr hs
  simp only [scale758 hs (hp i), scale758 hs (hq i),rescale1396,Matrix.smul_apply,
    smul_eq_mul,← Complex.ofReal_inv,Complex.re_ofReal_mul]
  rw [Real.log_mul h.ne' (hl i).ne',Real.log_mul (inv_ne_zero h.ne') (hu i).ne',
    Real.log_inv,Real.log_sqrt hs.le]
  ring

theorem node1397 (p q : D → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hl : ∀ i, 0 < (w.L i i).re) (hu : ∀ i, 0 < (w.U i i).re) (u : X → D → ℂ) :
    tax807 (fun i => s * p i) (fun i => s * q i) (rescale1396 w hs) +
      charge746 (rescale1396 w hs) u = s * (charge746 w u + tax807 p q w) := by
  rw [tax1397 w hs p q hp hq hl hu,charge1397,mul_add,add_comm]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.charge1397
#print axioms Erdos366.Skeleton.Neutral.tax1397
#print axioms Erdos366.Skeleton.Neutral.node1397
