import SK159LogVolume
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

variable {E : Type} [Field E] [NumberField E]
  {C : Type} [Fintype C] {N : ℕ}

/-- Reorder the rows and relation together. No condition on the matrix
or on the choice of column scale is needed here. -/
theorem logRead (A : Matrix C C (𝓞 E)) (e : Fin N ≃ C)
    (s : C → ℝ) (R : C → C → Prop) (ho : ∀ i j, i < j ↔ R (e i) (e j)) (i : Fin N) :
    gamma (A.submatrix e id) s (· < ·) i = gamma A s R (e i) := by
  unfold gamma
  refine sum_congr rfl fun σ _ => ?_
  dsimp only [Matrix.submatrix_apply,id_eq]
  have he : {z : EuclideanSpace ℂ C | ∃ j, j < i ∧
        z = WithLp.toLp 2 (fun c => σ (A (e j) c : E) * (s c : ℂ))} =
      {z : EuclideanSpace ℂ C | ∃ j, R j (e i) ∧
        z = WithLp.toLp 2 (fun c => σ (A j c : E) * (s c : ℂ))} := by
    ext z
    constructor
    · rintro ⟨j,hj,hz⟩
      exact ⟨e j,(ho j i).mp hj,hz⟩
    · rintro ⟨j,hj,hz⟩
      exact ⟨e.symm j,(ho _ i).mpr (by simpa using hj),by simpa using hz⟩
  rw [he]

/-- An integral determinant-one matrix in any reading order contributes
only the column scaling to the total, at every embedding. -/
theorem logUnitRows [DecidableEq C] (A : Matrix C C (𝓞 E)) (e : Fin N ≃ C)
    (s : C → ℝ) (hs : ∀ c, s c ≠ 0) (hd : A.det = 1) :
    (∑ i, gamma (A.submatrix e id) s (· < ·) i) =
    ∑ _σ : E →ₐ[ℚ] ℂ, Real.log ‖∏ j, (s (e j) : ℂ)‖ := by
  unfold gamma
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  let r : Fin N → EuclideanSpace ℂ C := fun i =>
    WithLp.toLp 2 (fun c => σ (A (e i) c : E) * (s c : ℂ))
  let θ := σ.toRingHom.comp (algebraMap (𝓞 E) E)
  have he : (Matrix.of fun i j => r i (e j)) =
      θ.mapMatrix (A.submatrix e e) * Matrix.diagonal (fun j => (s (e j) : ℂ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    rfl
  have hk : (Matrix.of fun i j => r i (e j)).det = ∏ j, (s (e j) : ℂ) := by
    rw [he, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det,
      Matrix.det_submatrix_equiv_self, hd, map_one, one_mul]
  have hn : (Matrix.of fun i j => r i (e j)).det ≠ 0 := by
    rw [hk]
    exact prod_ne_zero_iff.mpr fun i _ => Complex.ofReal_ne_zero.mpr (hs _)
  exact (logVolume r e hn).trans (by rw [hk])

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.logRead
#print axioms Erdos366.Skeleton.Neutral.logUnitRows
