import SK182Place
import SK149Tail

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
variable (b : Stage d)

/-- Simultaneous form, selecting one basis per place, with a single
gap threshold before t and a single height threshold before U. -/
theorem stage182 (hd : d.Regular) (h : inputs d b) :
    ∃ (B : ∀ p : ↥b.pr, PPlace E p.val.val →
        Erdos366.ManyBlocks.Plan (Fintype.card (Option S)) (Fintype.card (Coord n S)))
      (R : ∀ p v, Bases (𝓞 E) (B p v)),
      (∀ p v, (assemble (B p v) (R p v)).val =
          (flag d b p.val v).submatrix b.yOrd.symm b.yOrd.symm ∧
        owner (B p v) = blockOrder182 d b ∧
        ∀ (t : Option S → ℝ) j, shifted (B p v) (offset182 d t) j =
          t (SlotEnergy.block (b.yOrd.symm j)) + w d b p.val v (b.yOrd.symm j)) ∧
      ((∀ (p : ↥b.pr) v, contacts182 d b p.val v - packetContactAt d p.val v ≤
          heads182 d b p.val v (B p v) (R p v) - graphVolume d b p.val v) →
        Exchange d b) := by
  choose B R D use using fun (p : ↥b.pr) (v : PPlace E p.val.val) =>
    place182 d b p.val v hd h p.property
  refine ⟨B,R,fun p v => ⟨(use p v).1,(use p v).2.1,(use p v).2.2.1⟩,fun hr => ?_⟩
  have hl : ∀ᶠ M : ℝ in atTop, ∀ p v, D p v ≤ M :=
    eventually_all.mpr fun p => eventually_all.mpr fun v => eventually_ge_atTop _
  obtain ⟨M,hM⟩ := hl.exists
  refine ⟨M,fun t ht => ?_⟩
  have low (p : ↥b.pr) (v : PPlace E p.val.val) : gaps d b (D p v) t := by
    intro i z hz
    exact ⟨lt_of_le_of_lt (hM p v) (ht i z hz).1,(ht i z hz).2⟩
  choose U₀ hu using fun p v => (use p v).2.2.2 t (low p v)
  have top : ∀ᶠ V : ℝ in atTop, ∀ p v, U₀ p v ≤ V :=
    eventually_all.mpr fun p => eventually_all.mpr fun v => eventually_ge_atTop _
  obtain ⟨V,hV⟩ := top.exists
  refine ⟨V,fun U hU hi sys q hc p hp v => ?_⟩
  exact hu ⟨p,hp⟩ v U ((hV _ _).trans_lt hU) hi sys q hc (fun _ => hr ⟨p,hp⟩ v)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.stage182
