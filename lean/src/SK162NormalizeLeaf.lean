import SK162Bill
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

variable (a : Plan d G) (p : Nat.Primes) (v : PPlace E p.val)

omit [IsGalois ℚ E] in
/-- The auxiliary index and the output mass disappear on undoing
the leaf normalization. The one remaining divisor is the leaf share. -/
theorem marker_leaf (i : ↥d.positiveMass) (l : L) :
    oldLeaf d a i l (fun σ I J => oldPairAt a.κ₀ σ I J p v) * ((a.A : ℝ) * a.out.mass) =
      ∑ α, ∑ w ∈ a.old α, if w.1 = l then
        markerRebate d a p v (.inl (.inl i)) w else 0 := by
  have ha : 0 < (a.A : ℝ) := Nat.cast_pos.mpr a.many
  have hm := a.out.mass_pos
  have hs : 0 < share d l := by unfold share; positivity
  have ratio (T : ℝ) : (a.tag l).mass / a.out.mass / share d l * (T / a.A) *
      ((a.A : ℝ) * a.out.mass) = (a.tag l).mass * (T / share d l) := by field_simp
  rw [oldLeaf,ratio,Finset.sum_comm,sum_div,mul_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm,sum_div,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : w.1 = l
  · subst l
    simp only [ite_true,markerRebate,now,onX,Sum.elim_inl]
  · simp only [ite_eq_right h,sum_const_zero,zero_div,mul_zero]

omit [IsGalois ℚ E] in
/-- Empty padded and coordinate columns cannot earn a rebate. -/
theorem marker_column (α : Fin a.A) :
    (∑ j : Current d, ∑ w ∈ a.old α, markerRebate d a p v j w) =
      ∑ i : ↥d.positiveMass, ∑ w ∈ a.old α, markerRebate d a p v (.inl (.inl i)) w := by
  simp [Current,Padded,Fintype.sum_sum_type,markerRebate,now,onX]

omit [IsGalois ℚ E] in
/-- A rebate is counted exactly once on its own leaf in each column. -/
theorem marker_rebates :
    (∑ α, ∑ j : Current d, ∑ w ∈ a.old α, markerRebate d a p v j w) =
      oldBudget d a (fun σ I J => oldPairAt a.κ₀ σ I J p v) * ((a.A : ℝ) * a.out.mass) := by
  simp only [marker_column,oldBudget,sum_mul,marker_leaf]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := (univ : Finset L))]
  refine sum_congr rfl fun α _ => ?_
  rw [sum_comm (s := (univ : Finset L))]
  refine sum_congr rfl fun w _ => ?_
  simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.marker_leaf
#print axioms Erdos366.Skeleton.Neutral.marker_column
#print axioms Erdos366.Skeleton.Neutral.marker_rebates
