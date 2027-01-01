import SK182Move
import SK182Joint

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
variable (b : Stage d) (p : Nat.Primes) (v : PPlace E p.val)

/-- A fixed place. The one remaining real comparison is needed only
at positive overlap. The chosen plan, basis and separation bound are
independent of t, U, prices and all jet precisions. -/
theorem place182 (hd : d.Regular) (h : inputs d b) (hp : p ∈ b.pr) :
    ∃ (B : Erdos366.ManyBlocks.Plan (Fintype.card (Option S)) (Fintype.card (Coord n S)))
      (R : Bases (𝓞 E) B) (M : ℝ),
      (assemble B R).val = (flag d b p v).submatrix b.yOrd.symm b.yOrd.symm ∧
      owner B = blockOrder182 d b ∧
      (∀ (t : Option S → ℝ) j, shifted B (offset182 d t) j =
        t (SlotEnergy.block (b.yOrd.symm j)) + w d b p v (b.yOrd.symm j)) ∧
      ∀ t, gaps d b M t → ∃ U₀ : ℝ, ∀ U > U₀, high d b t U →
      ∀ (sys : WindowPrice.System E) (q : ∀ G, Calibration.Plan d G),
        calibrated d b U sys q →
        (0 < overlap d b t p v →
          contacts182 d b p v - packetContactAt d p v ≤
          heads182 d b p v B R - graphVolume d b p v) →
        rowTail d b t U p v q hp := by
  have hb := h.2.2.2.1
  obtain ⟨B,R,M,hR,he,hshift,hu⟩ := joint182 d b p v hd hb h.2.2.2.2.1 hp (h.1.1 p v).2.1
  refine ⟨B,R,M,hR,he,hshift,fun t ht => ?_⟩
  obtain ⟨U₀,hs⟩ := hu t ht
  refine ⟨U₀,fun U hU hi sys q hc hrem => ?_⟩
  by_cases hl : 0 < overlap d b t p v
  · obtain ⟨k,C,hk,hC,hj⟩ := hs U hU hi
    have hg := hc.2.1.1
    refine actual178 d b t U p v sys q hp hc k hk ?_
    filter_upwards [paid182 d b p v B R t U hp hi hC hj q hg,
      growth d U q hg, floors d q hg] with g hs₀ hh hf
    intro l _ hl₁
    obtain ⟨L₀,D,hpaid⟩ := hs₀ l hl₁
    refine ⟨L₀,D,fun u _ _ h F hr hs hn hsu Z => ?_⟩
    exact move182 d b p v B R t U hd hb hp hR (hshift t) (hrem hl)
      (q g) l k u h F (hpaid F.prec hr F.root hs) hn hsu hf
      (fun i => (lt_add_of_pos_right _ hi.1).le.trans (hh.2 i).le) hh.1.le Z
  · exact nonpositive178 d b t U p v sys q hp hc (le_of_not_gt hl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.place182
