import SK160Refine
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

variable (p : Plan d G) (i : ↥d.positiveMass) (l : L)

/-- Reindex by the first automorphism, and then separate ordinary and
reflected second labels. No arbitrary order is imposed on the bands. -/
theorem nominalAt (hp : currentBands d p) (φ : E →+* ℂ) (hi : ¬ComplexEmbedding.IsReal φ)
    (s : ℝ) (hs : 0 < s) :
    directFee ((p.current i).filter (fun z => z.1 = l)) (plainCell s) φ =
      s * ∑ g : Gal(E/ℚ), rawLabel d.mesh.N d.mesh.z
        (gridValues d.mesh.z (SlotEnergy.indicator d.marked i.val l) g)
        (gridValues d.mesh.z (SlotEnergy.indicator d.marked i.val l) (partner φ g)) := by
  have hr (z : FeeLabel E L) : (plainCell s z).1 ≤ (plainCell s z).2 :=
    mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le z.2.2.pos z.2.2.lt.le) hs.le
  rw [directFull _ _ φ hi (fun z _ => hr z)]
  let U := (p.current i).filter fun z => z.1 = l
  have hf (g : Gal(E/ℚ)) :
      (U.filter fun z => z.2.1 = g) = listAt d p i l g := by
    simp only [U,listAt,filter_filter]
  simp_rw [show ∀ g : Gal(E/ℚ),
      (((p.current i).filter (fun z => z.1 = l)).filter fun z => z.2.1 = g) =
      listAt d p i l g from hf]
  conv_lhs =>
    lhs
    lhs
    rw [current_by_label d p i l]
  conv_lhs =>
    lhs
    rhs
    lhs
    rw [current_by_label d p i l]
  rw [sum_div,← sum_sub_distrib,sum_div,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  have h (z : FeeLabel E L) (hz : z ∈ listAt d p i l g) : z.2.1 = g :=
    (mem_filter.mp hz).2.2
  have replace (F : Gal(E/ℚ) → FeeLabel E L → ℝ) :
      (∑ z ∈ listAt d p i l g, F z.2.1 z) = ∑ z ∈ listAt d p i l g, F g z :=
    sum_congr rfl fun z hz => by rw [h z hz]
  have e := replace (fun a z =>
    (∑ w ∈ listAt d p i l a, rawBetween (plainCell s z) (plainCell s w)) +
    (∑ w ∈ listAt d p i l (partner φ a), rawBetween (plainCell s z) (mirror (plainCell s w))))
  dsimp only [listAt] at e
  simp only [listAt]
  rw [e, sum_add_distrib]
  exact oneFeeLabel d p hp i l s g hs φ

theorem nominalA (hp : currentBands d p) (hi : Imaginary E) :
    (∑ φ : E →+* ℂ, directFee ((p.current i).filter (fun z => z.1 = l))
      (plainCell (share d l)⁻¹) φ) / Module.finrank ℚ E =
    sourceA d.mesh.N d.mesh.z (SlotEnergy.indicator d.marked i.val l) / share d l := by
  have hs : 0 < (share d l)⁻¹ := by unfold share; positivity
  have h φ := nominalAt d p i l hp φ (hi φ) _ hs
  simp_rw [h]
  rw [← mul_sum,sourceA]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.nominalAt
#print axioms Erdos366.Skeleton.Neutral.nominalA
