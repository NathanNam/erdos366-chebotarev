import SK159LogRows
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.Beal.ProbeCalculus Erdos366.LeafScale
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

/-- The flag and the identity have the same total log length. The row
permutation is applied on both sides and the symmetric substitution
has determinant one before any embedding. No shift restriction enters. -/
theorem totalGamma (ho : ordered d b) (p : Nat.Primes) (v : PPlace E p.val) :
    (∑ i : TestIndex d, gamma (localBasis d b p v) (graphScale d) (· < ·) i) =
    ∑ i : Current d, gamma (pureBasis d b.rows) (graphScale d)
      (pureBefore d b.xOrd b.yOrd) i := by
  let f := (b.family p v).f
  let A : Matrix (Current d) (Current d) (𝓞 E) :=
    Matrix.fromBlocks 1 (-b.rows) 0 (flag d b p v)
  have hf : flag d b p v =
      Matrix.fromBlocks (SymStep.powerMatrix n (f.i : 𝓞 E) f.j f.k f.l) 0 0 1 := by
    ext i j
    cases i <;> cases j <;> simp [flag,SymStep.powerMatrix,f,Matrix.one_apply]
  have hd : (f.i : 𝓞 E) * f.l - f.j * f.k = 1 := by exact_mod_cast f.det
  have ha : A.det = 1 := by
    unfold A
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,hf,
      Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,SymStep.powerMatrix_det,hd,one_pow,
      one_mul,one_mul]
  have he : localBasis d b p v = A.submatrix b.readAt id := by
    ext i j
    cases h : b.readAt i <;> cases j <;>
      simp [localBasis,h,pureBasis,A,Matrix.one_apply]
  have hp : (pureBasis d b.rows).det = 1 := by
    have eq : pureBasis d b.rows = Matrix.fromBlocks 1 (-b.rows) 0 1 := by
      ext i j
      cases i <;> cases j <;> simp [pureBasis,Matrix.one_apply]
    rw [eq,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,Matrix.det_one,one_mul]
  have hs : ∀ j, graphScale d j ≠ 0 := by
    rintro (i|j)
    · exact (Real.exp_pos _).ne'
    · exact one_ne_zero
  rw [he, logUnitRows A b.readAt _ hs ha,
    ← logUnitRows (pureBasis d b.rows) b.readAt _ hs hp]
  exact Fintype.sum_equiv b.readAt _ _
    (logRead (pureBasis d b.rows) b.readAt _ _ ho.2.2)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.totalGamma
