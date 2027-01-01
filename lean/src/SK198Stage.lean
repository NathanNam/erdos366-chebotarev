import SK198Volume
import SK198Single
import SK198Contact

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
open Erdos366.Leading Erdos366.SourceLists Erdos366.Fibres Erdos366.Cells
open OAI.NumberTheory.Beal.Jets MeasureTheory
variable (b : Stage d) (p : Nat.Primes) (v : PPlace E p.val)
  (B : Erdos366.ManyBlocks.Plan (Fintype.card (Option S)) (Fintype.card (Coord n S)))
  (R : Bases (𝓞 E) B)
local notation "e₀" => Erdos366.SplitDigits.incl v.val
local notation "Y₀" => listData182 d b v.val e₀

theorem heads198 (he : Even n) (hd : d.Regular) (hi : inputs d b)
    (hf : (assemble B R).val = (flag d b p v).submatrix b.yOrd.symm b.yOrd.symm)
    (ho : owner B = blockOrder182 d b)
    (hs : ∀ (t : Option S → ℝ) j, shifted B (offset182 d t) j =
      t (SlotEnergy.block (b.yOrd.symm j)) + w d b p v (b.yOrd.symm j)) :
    heads182 d b p v B R = graphVolume d b p v := by
  have hfin := finite198 d b p v B hd ho hi.2.2.2.1
  have hw : shifted B 0 = w d b p v ∘ b.yOrd.symm := by
    have e : offset182 d 0 = 0 := by funext i; simp [offset182]
    funext i
    rw [← e,hs,Pi.zero_apply,zero_add,Function.comp_apply]
  unfold heads182 graphVolume
  rw [← Fin.sum_univ_eq_sum_range,← Equiv.sum_comp (rank182 d),Fintype.sum_option]
  rw [symmetric198 d b p v B R he ho hw hf hi hfin]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun s _ => ?_)
  exact single198 d b p v B R ho hw hf hi.2.2.2.1 hfin s

theorem compare198 (he : Even n) (hd : d.Regular) (hi : inputs d b) : Exchange d b := by
  obtain ⟨X,F,hX,h⟩ := stage182 d b hd hi
  apply h
  intro p v
  obtain ⟨hf,ho,hs⟩ := hX p v
  rw [heads198 d b p.val v (X p v) (F p v) he hd hi hf ho hs,contact198,sub_self,sub_self]

theorem exchange198 : EachStage (@Exchange) := by
  intro K _ _ _ _ a c _ F hw hs m _ he I J M _ _ _ D hd Z hy u _ s hr k
  exact compare198 D (s k) he hd (hr.admissible D F Z u s hw hs hy k)

example : EachStage (@Exchange) := exchange198

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.heads198
#print axioms Erdos366.Skeleton.Neutral.compare198
#print axioms Erdos366.Skeleton.Neutral.exchange198
