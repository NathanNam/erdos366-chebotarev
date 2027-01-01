import SK182Cond
import SK182FlagPlan
import AM21End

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

/-- Row 33 instantiated with this stage's actual flags and leading rows.
The cut and price functions work for all admissible offset vectors. -/
theorem ordered182 (hd : d.Regular) (hp : padded d b) (ho : ordered d b) :
    ∃ (B : Erdos366.ManyBlocks.Plan (Fintype.card (Option S)) (Fintype.card (Coord n S)))
      (R : Bases (𝓞 E) B) (cuts : ℝ → ℕ) (prices : ℝ → ℝ),
      (assemble B R).val = (flag d b p v).submatrix b.yOrd.symm b.yOrd.symm ∧
      owner B = blockOrder182 d b ∧
      (∀ (t : Option S → ℝ) j, shifted B (offset182 d t) j =
        t (SlotEnergy.block (b.yOrd.symm j)) + w d b p v (b.yOrd.symm j)) ∧
      Erdos366.Leading.Uniform (v := v.val) (tileFamily178 d v.val.resPrime) (tileG182 d)
        (tileQ182 d) (tilePos182 d b) (separate182 d b v.val) cuts prices ∧
      OrderedClause (v := v.val) (tileFamily178 d v.val.resPrime) (tileG182 d)
        (tileQ182 d) (tilePos182 d b) (graphRows182 d b) B (separate182 d b v.val)
        (identity182 (Erdos366.BlockFlag.Local v.val.resPrime E) B) R
        (listData182 d b v.val) cuts prices := by
  obtain ⟨B,R,hR,he,hs⟩ := graphPlan182 d b p v ho
  obtain ⟨cuts,prices,hu,huse⟩ := Erdos366.Leading.theorem_6_21 (v := v.val)
    (tileFamily178 d v.val.resPrime) (tileG182 d) (tileQ182 d) (tilePos182 d b)
    (separate182 d b v.val)
  exact ⟨B,R,cuts,prices,hR,he,hs,hu,huse _ B _ R _
    (fun e => listStep182 d b v.val e hd) (fun e => conditions182 d b v.val e B he hp)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ordered182
