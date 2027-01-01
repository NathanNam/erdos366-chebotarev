import SK182FlagRank
import SK159AdmBasis

namespace Erdos366.Skeleton.Neutral
open scoped Classical
open NumberField OAI.NumberTheory.Beal
open Erdos366.ManyBlocks Erdos366.BlockFlag Erdos366.TwoBlocks Erdos366.HeadBlock

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 7500

open Global366 Global366.SlotEnergy
variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

open OAI.NumberTheory.Transcendence.Arith Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
variable [IsGalois ℚ E] (b : Stage d) (p : Nat.Primes) (v : PPlace E p.val)

/-- The symmetric and scalar basis has determinant one after simultaneous
permutation of its rows and columns to the stage's numerical order. -/
theorem integralUnit182 :
    IsUnit ((flag d b p v).submatrix b.yOrd.symm b.yOrd.symm) := by
  let f := (b.family p v).f
  have hf : flag d b p v =
      Matrix.fromBlocks (SymStep.powerMatrix n (f.i : 𝓞 E) f.j f.k f.l) 0 0 1 := by
    ext i j
    cases i <;> cases j <;> simp [flag,SymStep.powerMatrix,f,Matrix.one_apply]
  have hd : (f.i : 𝓞 E) * f.l - f.j * f.k = 1 := by exact_mod_cast f.det
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_submatrix_equiv_self,hf,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,SymStep.powerMatrix_det,hd,one_pow,one_mul]
  exact isUnit_one

theorem offBlock182 (i j : Fin (Fintype.card (Coord n S)))
    (h : blockOrder182 d b i ≠ blockOrder182 d b j) :
    (flag d b p v).submatrix b.yOrd.symm b.yOrd.symm i j = 0 := by
  have hn : SlotEnergy.block (b.yOrd.symm i) ≠ SlotEnergy.block (b.yOrd.symm j) :=
    fun e => h (congrArg (fun z => (rank182 d z).val) e)
  rw [Matrix.submatrix_apply]
  generalize b.yOrd.symm i = u, b.yOrd.symm j = z at hn ⊢
  cases u <;> cases z <;> simp_all [flag,SlotEnergy.block]

/-- The unused local branch in the joint ordered theorem may always
be supplied with a unit basis. -/
def identity182 (A : Type) [CommRing A] {k m : ℕ}
    (B : Erdos366.ManyBlocks.Plan k m) : Bases A B := by
  induction B with
  | one => exact ⟨1,isUnit_one⟩
  | snoc _ _ ih => exact (ih,⟨1,isUnit_one⟩)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.integralUnit182
#print axioms Erdos366.Skeleton.Neutral.offBlock182
#print axioms Erdos366.Skeleton.Neutral.identity182
