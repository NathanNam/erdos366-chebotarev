import SK161TagsBase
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

variable (a : Plan d G)

/-- Sum along the leaf and the batch before dividing by A. The Frobenius
argument is σ g⁻¹. Alternate labels at the same current frequency must
be kept distinct, even when their intervals coincide. -/
def oldLeaf (i : ↥d.positiveMass) (l : L) (f : Gal(E/ℚ) → Band → Band → ℝ) : ℝ :=
  ((a.tag l).mass / a.out.mass / share d l) *
    ((∑ z ∈ (a.current i).filter (fun z => z.1 = l),
      ∑ α, ∑ w ∈ a.old α, if w.1 = l then
        f (w.2.1 * z.2.1⁻¹) z.2.2 w.2.2 else 0) / a.A)

def oldBudget (f : Gal(E/ℚ) → Band → Band → ℝ) : ℝ :=
  ∑ i : ↥d.positiveMass, ∑ l : L, oldLeaf d a i l f

omit [IsGalois ℚ E] in
theorem oldBudget_smul (c : ℝ) (f : Gal(E/ℚ) → Band → Band → ℝ) :
    oldBudget d a (fun σ I J => c * f σ I J) = c * oldBudget d a f := by
  simp only [oldBudget,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  unfold oldLeaf
  rw [mul_left_comm c,← mul_div_assoc c]
  simp only [mul_sum,mul_ite,mul_zero]

omit [IsGalois ℚ E] in
theorem oldBudget_sum {T : Type} (A : Finset T) (f : T → Gal(E/ℚ) → Band → Band → ℝ) :
    oldBudget d a (fun σ I J => ∑ j ∈ A, f j σ I J) =
      ∑ j ∈ A, oldBudget d a (f j) := by
  unfold oldBudget
  rw [sum_comm (s := A)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := A)]
  refine sum_congr rfl fun l _ => ?_
  unfold oldLeaf
  rw [← mul_sum,← sum_div,sum_comm (s := A)]
  congr 2
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm (s := A)]
  refine sum_congr rfl fun α _ => ?_
  rw [sum_comm (s := A)]
  refine sum_congr rfl fun w _ => ?_
  split <;> simp_all

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.oldLeaf
#print axioms Erdos366.Skeleton.Neutral.oldBudget
#print axioms Erdos366.Skeleton.Neutral.oldBudget_smul
#print axioms Erdos366.Skeleton.Neutral.oldBudget_sum
