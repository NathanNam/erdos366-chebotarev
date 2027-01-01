import SK162NormalizeLeaf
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
open OAI.NumberTheory.Beal.Profile OAI.NumberTheory.Beal.SpectralBound OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Cone
set_option maxHeartbeats 7600000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
  (b : Stage d) (t : Option S → ℝ) (U : ℝ)

omit [IsGalois ℚ E] in
/-- Summing once per batch coordinate multiplies both the nominal
capacities and the rebates by the same factor. -/
theorem markerTotal_normalized (a : Plan d G) (pr : Finset Nat.Primes)
    (l : ℕ) (p : Nat.Primes) (v : PPlace E p.val) :
    markerTotal d a p v / normalizer (first d a) =
      reducedCapacity d a (onX d) pr l (markerTop d p) 0 -
      oldBudget d a (fun σ I J => oldPairAt a.κ₀ σ I J p v) := by
  have ha : 0 < (a.A : ℝ) := Nat.cast_pos.mpr a.many
  have hm := a.out.mass_pos
  have hb := Erdos366.LeafScale.batch_pos G
  simp only [markerTotal,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,← mul_add]
  simp only [sum_sub_distrib,← add_sub_assoc]
  rw [marker_rebates]
  simp only [reducedCapacity,mul_zero,add_zero,markerBill]
  rw [show normalizer (first d a) = (a.A : ℝ) * batch G * a.out.mass from rfl]
  have ratio (u w : ℝ) :
      (batch G : ℝ) * (u - w * ((a.A:ℝ) * a.out.mass)) /
        ((a.A:ℝ) * batch G * a.out.mass) =
        u * batch G / ((a.A:ℝ) * batch G * a.out.mass) - w := by
    field_simp
  exact ratio _ _

/-- The price bound includes the scaled background on each side.
Subtract it before dividing by the common positive normalizer. -/
theorem oldLocalAt_of_markerTotal (a : Plan d G) (sys : WindowPrice.System E)
    (l : ℕ) (p : Nat.Primes) (v : PPlace E p.val)
    (h : (sys.W v.val a.κ₀).cost (reducedPrior (first d a) b.pr l (markerTop d p) 0) ≤
      (sys.W v.val a.κ₀).cost ((first d a).background.scale
        (usedFraction G (markerTop d p) 0)) + markerTotal d a p v) :
    oldLocalAt d b a sys l p v := by
  have hn : 0 < normalizer (first d a) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr a.many) (Erdos366.LeafScale.batch_pos G)) a.out.mass_pos
  have hm := div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr h) hn.le
  rw [markerTotal_normalized d a b.pr l p v] at hm
  exact le_sub_comm.mp hm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.markerTotal_normalized
#print axioms Erdos366.Skeleton.Neutral.oldLocalAt_of_markerTotal
