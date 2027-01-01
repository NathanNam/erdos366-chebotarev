import SK182Residual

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


open Erdos366.Leading Erdos366.SourceLists Global366.GainLink.Packet
open Global366.GainLink
variable (b : Stage d) (p : Nat.Primes) (v : PPlace E p.val)
local notation "e₀" => Erdos366.SplitDigits.incl v.val
local notation "Y₀" => listData182 d b v.val e₀
local notation "q" => (v.val.resPrime.val:ℝ)

private theorem listOcc198 (g : Gal(E/ℚ)) (t : ℝ)
    (D : Batch E (Fintype.card (Coord n S))) (he : D = batch182 d b g t) (i : Idx D) :
    ∃ c : Coord n S, labels D i = (rank182 d (SlotEnergy.block c)).val ∧
      0 < finalOrders d.scalar n g t c ∧ orders D i = finalOrders d.scalar n g t c ∧
      ∀ j, coeffs D i (b.yOrd j) = d.rows.finalRows g t c j := by
  subst D
  let c := liveEquiv182 d b g t i
  refine ⟨c.val,listLabel182 d b g t i,c.property,listOrder182 d b g t i,?_⟩
  intro j
  rw [listRow182, stageRow, Equiv.symm_apply_apply]

/-- Recover the branch and original final coordinate of every occurrence,
before restricting to a block. -/
theorem occInfo198 {u : ℝ} (hu : 0 < u) (i : Occ Y₀ u) :
    ∃ (g : Gal(E/ℚ)) (c : Coord n S),
      i.1.2 = branch182 v.val e₀ g ∧
      blockAt Y₀ u i = (rank182 d (SlotEnergy.block c)).val ∧
      0 < finalOrders d.scalar n g (q^i.1.1*u) c ∧
      orderAt Y₀ u i = finalOrders d.scalar n g (q^i.1.1*u) c ∧
      ∀ j, rowAt Y₀ u i (b.yOrd j) = d.rows.finalRows g (q^i.1.1*u) c j := by
  have hp : 0 < q := by exact_mod_cast v.val.resPrime.property.pos
  have hh : ∃ g, branch182 v.val e₀ g = i.1.2 := by
    by_contra hn
    have h : 0 < (readList Y₀ u i.1).length := lt_of_le_of_lt (Nat.zero_le _) i.2.isLt
    rw [readList,listAbsent182 d b v.val e₀ _ hn] at h
    exact Nat.not_lt_zero _ h
  obtain ⟨g,hg⟩ := hh
  have hl : readList Y₀ u i.1 = batch182 d b g (q^i.1.1*u) := by
    rw [readList,← hg,listAt182 _ _ _ _ _ _ (by positivity)]
  obtain ⟨c,hc⟩ := listOcc198 d b g _ _ hl i.2
  exact ⟨g,c,hg.symm,hc⟩

/-- Every positive final coordinate occurs in the list at the specified
shift and branch, with its given order, label and entire row. -/
theorem occExists198 {u : ℝ} (hu : 0 < u) (r : ℤ) (g : Gal(E/ℚ)) (c : Coord n S)
    (hc : 0 < finalOrders d.scalar n g (q^r*u) c) :
    ∃ i : Occ Y₀ u, i.1 = (r,branch182 v.val e₀ g) ∧
      blockAt Y₀ u i = (rank182 d (SlotEnergy.block c)).val ∧
      orderAt Y₀ u i = finalOrders d.scalar n g (q^r*u) c ∧
      ∀ j, rowAt Y₀ u i (b.yOrd j) = d.rows.finalRows g (q^r*u) c j := by
  let t := q^r*u
  let D := readList Y₀ u (r,branch182 v.val e₀ g)
  have hp : 0 < q := by exact_mod_cast v.val.resPrime.property.pos
  have hl : D = batch182 d b g t := listAt182 d b v.val e₀ g t (by unfold t; positivity)
  have he : ∃ i : Idx D, labels D i = (rank182 d (SlotEnergy.block c)).val ∧
      orders D i = finalOrders d.scalar n g t c ∧
      ∀ j, coeffs D i (b.yOrd j) = d.rows.finalRows g t c j := by
    rw [hl]
    obtain ⟨i,hi⟩ := (liveEquiv182 d b g t).surjective ⟨c,hc⟩
    refine ⟨i,?_,?_,?_⟩
    · rw [listLabel182,hi]
    · rw [listOrder182,hi]
    intro j
    rw [listRow182,stageRow,hi,Equiv.symm_apply_apply]
  obtain ⟨i,hi⟩ := he
  exact ⟨⟨_,i⟩,rfl,hi⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.occInfo198
#print axioms Erdos366.Skeleton.Neutral.occExists198
