import SK182FlagBasis
import SK182FlagBuild
import SK159Adm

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

/-- The plan keeps the original stage order and its integral rows.
It works simultaneously for every offset vector. -/
theorem graphPlan182 (ho : ordered d b) :
    ∃ B : Erdos366.ManyBlocks.Plan (Fintype.card (Option S)) (Fintype.card (Coord n S)),
    ∃ R : Bases (𝓞 E) B,
      (assemble B R).val = (flag d b p v).submatrix b.yOrd.symm b.yOrd.symm ∧
      owner B = blockOrder182 d b ∧
      ∀ (t : Option S → ℝ) j, shifted B (offset182 d t) j =
        t (SlotEnergy.block (b.yOrd.symm j)) + w d b p v (b.yOrd.symm j) := by
  obtain ⟨B,R,hR,hb,h⟩ := assemblePlan182 (k := Fintype.card (Option S))
    (blockOrder182 d b) (fun j => w d b p v (b.yOrd.symm j))
    _ Fintype.card_pos (blockMono182 d b ho) (fun _ => Fin.isLt _)
    (integralUnit182 d b p v) (offBlock182 d b p v)
  refine ⟨B,R,hR,hb,fun t j => ?_⟩
  rw [h,blockOrder182,offsetAt182]

theorem boundsFlag182 (ho : ordered d b) (hp : p ∈ b.pr)
    (hw : 0 ≤ (b.family p v).w) (t : Option S → ℝ) (U : ℝ) {M : ℝ}
    (hg : gaps d b M t) (hu : high d b t U) :
    ∀ j, 0 ≤ t (SlotEnergy.block (b.yOrd.symm j)) + w d b p v (b.yOrd.symm j) ∧
      t (SlotEnergy.block (b.yOrd.symm j)) + w d b p v (b.yOrd.symm j) ≤ U := by
  have hg' : gaps d b 0 t := fun i z hz => ⟨(hg i z hz).2.1,(hg i z hz).2⟩
  intro j
  have h := (mixedProfile d b t U p v ho hg' hu hp hw).2
    (b.readAt.symm (.inr (b.yOrd.symm j)))
  simpa only [localDepth,Equiv.apply_symm_apply,Sum.elim_inr] using h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.graphPlan182
#print axioms Erdos366.Skeleton.Neutral.boundsFlag182
