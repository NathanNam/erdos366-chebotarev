import SK160Full
import SK160Mesh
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

variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

def byEnds (F : ℝ × ℝ → ℝ) : Prop := ∃ H : ℝ → ℝ, ∀ D, F D = H D.2 - H D.1

private def absF (x : ℝ) := |x| * Real.log |x|

private theorem endsLeft (B : ℝ × ℝ) : byEnds (fun D => rawBetween D B) := by
  refine ⟨fun x => absF (B.1 - x) - absF (B.2 - x),fun D => ?_⟩
  simp only [rawBetween,absF]
  ring

private theorem endsRight (D : ℝ × ℝ) : byEnds (fun B => rawBetween D B) :=
  ⟨fun y => absF (y - D.1) - absF (y - D.2),fun B => by simp only [rawBetween,absF]; ring⟩

private theorem endsMirror (D : ℝ × ℝ) : byEnds (fun B => rawBetween D (mirror B)) := by
  refine ⟨fun y => absF (-y - D.2) - absF (-y - D.1),fun B => ?_⟩
  simp only [rawBetween,mirror,absF]
  ring

def listAt (p : Plan d G) (i : ↥d.positiveMass) (l : L) (g : Gal(E/ℚ)) :=
  (p.current i).filter fun z => z.1 = l ∧ z.2.1 = g

def plainCell (s : ℝ) (z : FeeLabel E L) : ℝ × ℝ := recCell s z.2.2.lo z.2.2.hi

variable (p : Plan d G) (hp : currentBands d p) (i : ↥d.positiveMass) (l : L)
  (s : ℝ) (g : Gal(E/ℚ))

include hp in
theorem splitFee (F : ℝ × ℝ → ℝ) (hF : byEnds F) :
    (∑ z ∈ listAt d p i l g, F (plainCell s z)) =
      ∑ m ∈ range d.mesh.N, gridValues d.mesh.z (SlotEnergy.indicator d.marked i.val l) g m *
        F (feeCell s d.mesh.z m) := by
  obtain ⟨H,h⟩ := hF
  simp_rw [h]
  have he := current_mesh d p hp i l g (fun u => -H (s*(1/u)))
  simp only [neg_sub_neg] at he
  exact he

include hp in
theorem splitPairs (g' : Gal(E/ℚ)) (K : ℝ × ℝ → ℝ × ℝ → ℝ)
    (hl : ∀ B, byEnds (fun D => K D B)) (hr : ∀ D, byEnds (K D)) :
    (∑ z ∈ listAt d p i l g, ∑ a ∈ listAt d p i l g', K (plainCell s z) (plainCell s a)) =
      ∑ m ∈ range d.mesh.N, gridValues d.mesh.z (SlotEnergy.indicator d.marked i.val l) g m *
        ∑ k ∈ range d.mesh.N, gridValues d.mesh.z (SlotEnergy.indicator d.marked i.val l) g' k *
          K (feeCell s d.mesh.z m) (feeCell s d.mesh.z k) := by
  rw [sum_comm]
  have e₁ (B) := splitFee d p hp i l s g _ (hl B)
  have e₂ (D) := splitFee d p hp i l s g' _ (hr D)
  simp_rw [e₁]
  rw [sum_comm]
  simp_rw [← mul_sum,e₂]

include hp in
theorem oneFeeLabel [IsGalois ℚ E] (hs : 0 < s) (φ : E →+* ℂ) :
    ((∑ z ∈ listAt d p i l g, spanCost (plainCell s z)) -
      ((∑ z ∈ listAt d p i l g, ∑ a ∈ listAt d p i l g,
           rawBetween (plainCell s z) (plainCell s a)) +
       (∑ z ∈ listAt d p i l g, ∑ a ∈ listAt d p i l (partner φ g),
           rawBetween (plainCell s z) (mirror (plainCell s a)))) / 2) / 2 =
    s * rawLabel d.mesh.N d.mesh.z (gridValues d.mesh.z (SlotEnergy.indicator d.marked i.val l) g)
      (gridValues d.mesh.z (SlotEnergy.indicator d.marked i.val l) (partner φ g)) := by
  rw [splitFee d p hp i l s g spanCost ⟨linCost,fun _ => rfl⟩,
    splitPairs d p hp i l s g g rawBetween endsLeft endsRight,
    splitPairs d p hp i l s g (partner φ g) (fun D B => rawBetween D (mirror B))
      (fun B => endsLeft (mirror B)) endsMirror]
  conv_lhs => simp only [mul_sum]
  apply feeCell_label hs d.mesh.positive d.mesh.increasing
  intro m _
  simp [gridValues,SlotEnergy.indicator]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.byEnds
#print axioms Erdos366.Skeleton.Neutral.listAt
#print axioms Erdos366.Skeleton.Neutral.plainCell
#print axioms Erdos366.Skeleton.Neutral.splitFee
#print axioms Erdos366.Skeleton.Neutral.splitPairs
#print axioms Erdos366.Skeleton.Neutral.oneFeeLabel
