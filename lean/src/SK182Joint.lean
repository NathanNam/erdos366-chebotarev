import SK182Ordered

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.ManyBlocks Erdos366.BlockFlag Erdos366.HeadBlock
open Erdos366.Leading
variable (b : Stage d) (p : Nat.Primes) (v : PPlace E p.val)

/-- The separation threshold precedes all t. The bound on U is fixed
before a price system, calibrated sequence, cofactor or reading. -/
theorem joint182 (hd : d.Regular) (hp : padded d b) (ho : ordered d b)
    (hm : p ∈ b.pr) (hw : 0 ≤ (b.family p v).w) :
    ∃ (B : Erdos366.ManyBlocks.Plan (Fintype.card (Option S)) (Fintype.card (Coord n S)))
      (R : Bases (𝓞 E) B) (M : ℝ),
      (assemble B R).val = (flag d b p v).submatrix b.yOrd.symm b.yOrd.symm ∧
      owner B = blockOrder182 d b ∧
      (∀ (t : Option S → ℝ) j, shifted B (offset182 d t) j =
        t (SlotEnergy.block (b.yOrd.symm j)) + w d b p v (b.yOrd.symm j)) ∧
      ∀ t, gaps d b M t → ∃ U₀ : ℝ, ∀ U > U₀, high d b t U →
        ∃ (k : ℕ) (C : ℝ), 0 < k ∧ U < C ∧
          Joint (v := v.val) (tileFamily178 d v.val.resPrime) (tileG182 d) (tileQ182 d)
            U (tilePos182 d b) (graphRows182 d b) B (offset182 d t)
            (separate182 d b v.val) (identity182 (Erdos366.BlockFlag.Local v.val.resPrime E) B)
            R (listData182 d b v.val) k C := by
  obtain ⟨B,R,cost,price,hR,hb,hshift,hu,_,M,_,_,huse⟩ := ordered182 d b p v hd hp ho
  refine ⟨B,R,M,hR,hb,hshift,fun t ht => ?_⟩
  by_cases h : ∃ U, high d b t U
  · obtain ⟨V,hV⟩ := h
    have hl : ∀ j, 0 ≤ shifted B (offset182 d t) j := by
      intro j
      rw [hshift]
      exact (boundsFlag182 d b p v ho hm hw t V ht hV j).1
    obtain ⟨U₀,_,hk⟩ := huse _ (offsetGaps182 d b t ht) hl
    refine ⟨U₀, fun U hU hi => ?_⟩
    exact ⟨cost U,price U,(hu U hi.1.le).1,(hu U hi.1.le).2.1,(hk U hU.le).2.1⟩
  · exact ⟨0,fun U _ hi => (h ⟨U,hi⟩).elim⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.joint182
