import SK158End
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
  (p : Nat.Primes) (v : PPlace E p.val)

/-- Before applying the reading order, the mixed basis is triangular in the
two blocks. Its lower diagonal block is the integral symmetric substitution
together with the identity on the scalar rows. -/
theorem localBasis_bijective : Function.Bijective (localBasis d b p v).mulVec := by
  let f := (b.family p v).f
  let A : Matrix (Current d) (Current d) (𝓞 E) :=
    Matrix.fromBlocks 1 (-b.rows) 0 (flag d b p v)
  have hf : flag d b p v =
      Matrix.fromBlocks (SymStep.powerMatrix n (f.i : 𝓞 E) f.j f.k f.l) 0 0 1 := by
    ext i j
    cases i <;> cases j <;> simp [flag,SymStep.powerMatrix,f,Matrix.one_apply]
  have hd : (f.i : 𝓞 E) * f.l - f.j * f.k = 1 := by exact_mod_cast f.det
  have ha : IsUnit A.det := by
    unfold A
    rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,hf,
      Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,SymStep.powerMatrix_det,hd,one_pow,
      one_mul,one_mul]
    exact isUnit_one
  have hb : Function.Bijective A.mulVec := by
    have hl : Function.LeftInverse (A⁻¹).mulVec A.mulVec := by
      intro z
      rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul A ha,Matrix.one_mulVec]
    have hr : Function.RightInverse (A⁻¹).mulVec A.mulVec := by
      intro z
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A ha,Matrix.one_mulVec]
    exact ⟨hl.injective,hr.surjective⟩
  have he : localBasis d b p v = A.submatrix b.readAt id := by
    ext i j
    cases h : b.readAt i <;> cases j <;>
      simp [localBasis,h,pureBasis,A,Matrix.one_apply]
  let e : (Current d → 𝓞 E) ≃ (TestIndex d → 𝓞 E) :=
    Equiv.arrowCongr b.readAt.symm (Equiv.refl _)
  rw [he]
  exact e.bijective.comp hb

/-- Each fixed mixed basis satisfies the calibration bound eventually,
simultaneously over all entries and all embeddings. -/
theorem localBasis_bounded :
    ∀ᶠ G : ℕ in atTop, boundedEntries (localBasis d b p v) G := by
  unfold boundedEntries
  exact eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.localBasis_bijective
#print axioms Erdos366.Skeleton.Neutral.localBasis_bounded
