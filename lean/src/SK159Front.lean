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

variable (p : Nat.Primes) (v : PPlace E p.val)

/-- A difference row has precisely the same predecessor vectors in the
two readings. This includes differences whose depth ties the next row. -/
theorem gammaFront (ho : ordered d b) (i : Padded d) :
    gamma (localBasis d b p v) (graphScale d) (· < ·) (b.readAt.symm (.inl i)) =
    gamma (pureBasis d b.rows) (graphScale d) (pureBefore d b.xOrd b.yOrd) (.inl i) := by
  unfold gamma
  refine Finset.sum_congr rfl fun τ _ => ?_
  dsimp only
  have hrow (k : Padded d) :
      localBasis d b p v (b.readAt.symm (.inl k)) = pureBasis d b.rows (.inl k) := by
    funext c
    simp [localBasis]
  simp_rw [hrow]
  congr 4
  ext z
  change (∃ j, j < b.readAt.symm (.inl i) ∧ _) ↔ ∃ j, pureBefore _ _ _ j (.inl i) ∧ _
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [ho.2.2,Equiv.apply_symm_apply] at hj
    cases he : b.readAt j with
    | inl k =>
      refine ⟨.inl k, he ▸ hj, ?_⟩
      have eq := hrow k
      rw [← he,Equiv.symm_apply_apply] at eq
      simp_rw [eq, he]
    | inr k =>
      rw [he] at hj
      exact False.elim hj
  · rintro ⟨j,hj,rfl⟩
    cases j with
    | inl k =>
      refine ⟨b.readAt.symm (.inl k), ?_, ?_⟩
      · rwa [ho.2.2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      · simp_rw [hrow]
    | inr k => exact False.elim hj

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gammaFront
