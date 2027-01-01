import SK1786Delta
import SK1785End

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
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open WindowPrice
open scoped NumberField
set_option maxHeartbeats 800000
set_option maxRecDepth 11000
omit [IsGalois ℚ E]
variable {C : Type} [Fintype C] (p : Plan d G) (U : Appendix1784 d p)
    (j : C → Alphabet d) (sys : System E) (pr : Finset Nat.Primes) (l : ℕ) {e : ℝ}

theorem cancel1786 (e : ℝ) :
    (p.A:ℝ) * Fintype.card C * e / normalizer (restrictTo d p j) =
      (Fintype.card C:ℝ) * e / ((batch G:ℝ) * p.out.mass) := by
  have ha : (p.A:ℝ) ≠ 0 := by exact_mod_cast p.many.ne'
  change _ / ((p.A:ℝ) * batch G * p.out.mass) = _
  rw [mul_assoc (p.A:ℝ),mul_assoc (p.A:ℝ),mul_div_mul_left _ _ ha]

theorem augmentedPrior1786 (hc : cheap1785 d p U sys.C sys.v₀ 0 e) :
    |priorError d (augment1784 d p U) sys pr l j - priorError d p sys pr l j| ≤
      (Fintype.card C:ℝ) * e / ((batch G:ℝ) * p.out.mass) := by
  unfold priorError
  have same : capacity d (augment1784 d p U) pr j l = capacity d p pr j l := rfl
  rw [same,sub_sub_sub_cancel_right,restricted1784,← cancel1786 d p j]
  exact prior1786 sys pr l (restrictTo d p j) (extra1784 d p U j)
    (total1785 d p U sys.C j sys.C_transfer hc)

theorem augmentedInc1786 (hc : cheap1785 d p U sys.C sys.v₀ 0 e)
    {D : Type} [Fintype D] (M : Matrix D C (𝓞 E)) (w : D → ℝ) :
    |increment (restrictTo d (augment1784 d p U) j) sys pr l M w -
      increment (restrictTo d p j) sys pr l M w| ≤
      (Fintype.card C:ℝ) * e / ((batch G:ℝ) * p.out.mass) := by
  rw [restricted1784,← cancel1786 d p j]
  exact inc1786 sys pr l (restrictTo d p j) (extra1784 d p U j)
    (total1785 d p U sys.C j sys.C_transfer hc) M w

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cancel1786
#print axioms Erdos366.Skeleton.Neutral.augmentedPrior1786
#print axioms Erdos366.Skeleton.Neutral.augmentedInc1786
