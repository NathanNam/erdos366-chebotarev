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

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n) (b : Stage d)

/-- An enumeration of the positive rows restricts to an enumeration
of every higher level, without choosing a new order. -/
def detLift182 {J I : Type} (q : J → ℕ) (r : I → ℕ)
    (e : J ≃ {i // 1 ≤ r i}) (he : ∀ j, r (e j).val = q j)
    {k : ℕ} (hk : 0 < k) :
    Flag.Active q k ≃ {i // k ≤ r i} where
  toFun j := ⟨(e j.val).val, by rw [he]; exact j.property⟩
  invFun i := ⟨e.symm ⟨i.val,hk.trans_le i.property⟩, by
    rw [← he,Equiv.apply_symm_apply]; exact i.property⟩
  left_inv j := Subtype.ext (e.symm_apply_apply j.val)
  right_inv i := Subtype.ext (congrArg (fun j : {i // 1 ≤ r i} => j.val) (e.apply_symm_apply
    ⟨i.val,hk.trans_le i.property⟩))

theorem detSup182 {J I : Type} [Fintype J] [Fintype I] (q : J → ℕ) (r : I → ℕ)
    (e : J ≃ {i // 1 ≤ r i}) (he : ∀ j, r (e j).val = q j) :
    Finset.univ.sup q = Finset.univ.sup r := by
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    rw [← he]
    exact Finset.le_sup (f := r) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    by_cases hi : 1 ≤ r i
    · obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
      have h := he j
      rw [hj] at h
      exact h.le.trans (Finset.le_sup (f := q) (Finset.mem_univ _))
    · exact (Nat.eq_zero_of_not_pos hi).le.trans (Nat.zero_le _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.detLift182
#print axioms Erdos366.Skeleton.Neutral.detSup182
