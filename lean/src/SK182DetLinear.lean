import SK178Tile
import AM21Correction

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet
open Global366.RealLocal Erdos366.SourceLists
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8900

variable {E F V I J K : Type} [Field E] [NormedField F] [AddCommGroup V] [Module E V]
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]
  {old : I → V} {new : K → V}

/-- In every positive level each old row is multiplied by its own
factor. Its factor belongs on the right of the change matrix. -/
theorem detLinear182 (B : RowBasis E old new)
    (α : J ≃ I) (β : J ≃ K) (a : I → E) (M : Matrix J J E)
    (hc : ∀ i, ∑ j, M i j • (a (α j) • old (α j)) = new (β i)) :
    M * Matrix.diagonal (a ∘ α) = B.change.submatrix β α := by
  have hi := B.independent.comp α α.injective
  ext i j
  rw [Matrix.mul_diagonal, Matrix.submatrix_apply]
  apply Fintype.linearIndependent_iffₛ.mp hi (fun k => M i k * a (α k))
    (fun k => B.change (β i) (α k)) _ j
  simpa only [Function.comp_apply, mul_smul] using
    ((hc i).trans ((B.coordinates (β i)).trans
      (Equiv.sum_comp α (fun t => B.change (β i) t • old t)).symm))

/-- The sign of either indexing permutation disappears in absolute
value. The entire quotient, including every denominator, is embedded. -/
theorem detNorm182 (ρ : E →+* F) (B : RowBasis E old new)
    (α : J ≃ I) (β : J ≃ K) (a : I → E) (ha : ∀ i, a i ≠ 0) (M : Matrix J J E)
    (hc : ∀ i, ∑ j, M i j • (a (α j) • old (α j)) = new (β i)) :
    ‖ρ M.det‖ = ‖ρ (B.determinant / ∏ i, a i)‖ := by
  have hM := congrArg Matrix.det (detLinear182 B α β a M hc)
  rw [Matrix.det_mul, Matrix.det_diagonal] at hM
  simp only [Function.comp_apply] at hM
  rw [Equiv.prod_comp α a] at hM
  have hn : (∏ i, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)
  have hρ := Leading.norm_det ρ (α.trans B.reindex.symm) β
    (B.change.submatrix id B.reindex)
  have hr : (B.change.submatrix id B.reindex).submatrix β (α.trans B.reindex.symm) =
      B.change.submatrix β α := by ext; simp
  rw [hr, ← hM, map_mul, norm_mul] at hρ
  rw [map_div₀, norm_div, eq_div_iff (norm_ne_zero_iff.mpr
    ((map_ne_zero_iff ρ ρ.injective).mpr hn))]
  exact hρ

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.detLinear182
#print axioms Erdos366.Skeleton.Neutral.detNorm182
