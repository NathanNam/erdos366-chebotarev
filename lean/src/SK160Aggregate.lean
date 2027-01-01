import SK160Average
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

def nominalBill (a : Fin p.A) : ℝ :=
  let f := SlotEnergy.indicator d.marked i.val l
  sourceA d.mesh.N d.mesh.z f / share d l +
  R f / share d l * (omega d p a (.inl i) l + GainLink.fieldDisc E / 2 -
    Real.log (2 * Real.pi * Real.exp 1) / 2)

/-- At finite A the mean nominal bill is exactly the required one. The
Gamma adjustment and the contact subtraction occur once each. -/
theorem nominalBill_mean (hi : Imaginary E) :
    (∑ a, nominalBill d p i l a) / p.A = targetBill d p i l := by
  have ha : (p.A : ℝ) ≠ 0 := by exact_mod_cast p.many.ne'
  have hc : share d l ≠ 0 := by unfold share; positivity
  have he : (Module.finrank ℚ E : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  unfold nominalBill targetBill
  dsimp only
  rw [Mesh.value, Mesh.A, archGrid_source hi (d.leafStep i.val l),
    indicator_square d i.val l]
  unfold omega widthMean ellMean
  simp only [Sum.elim_inl,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_div,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

/-- A bound uniform in the auxiliary index survives the mean even
when the size of that index set varies with G. -/
theorem meanBill_le (hi : Imaginary E) (ε : ℝ)
    (h : ∀ a, currentCharge d p a i l / ((batch G : ℝ) * p.out.mass) ≤
      nominalBill d p i l a + ε) :
    currentBill d p i l ≤ targetBill d p i l + ε := by
  rw [currentBill,← nominalBill_mean d p i l hi]
  have ha : 0 < (p.A : ℝ) := by exact_mod_cast p.many
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (s := univ) fun a _ => h a) ha.le).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,add_div,
    mul_div_cancel_left₀ _ ha.ne']

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.nominalBill
#print axioms Erdos366.Skeleton.Neutral.nominalBill_mean
#print axioms Erdos366.Skeleton.Neutral.meanBill_le
