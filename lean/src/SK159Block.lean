import SK159Front
import SK159Scalar
import SK159Total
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

variable (p : Nat.Primes) (v : PPlace E p.val)

/-- Compare the two gamma vectors after undoing the mixed enumeration. -/
def mixedLog (j : Current d) : ℝ :=
  gamma (localBasis d b p v) (graphScale d) (· < ·) (b.readAt.symm j)

def plainLog (j : Current d) : ℝ :=
  gamma (pureBasis d b.rows) (graphScale d) (pureBefore d b.xOrd b.yOrd) j

/-- The total over both bases agrees by determinant one. Removing common
difference and scalar rows leaves the single symmetric block. -/
theorem symGamma (ho : ordered d b) :
    (∑ i : Fin (n+1), mixedLog d b p v (.inr (.inl i))) =
     ∑ i : Fin (n+1), plainLog d b (.inr (.inl i)) := by
  have ht : (∑ i : Current d, mixedLog d b p v i) = ∑ i : Current d, plainLog d b i := by
    unfold mixedLog plainLog
    exact (Equiv.sum_comp b.readAt.symm _).trans (totalGamma d b ho p v)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type (plainLog d b)] at ht
  have hx (i : Padded d) : mixedLog d b p v (.inl i) = plainLog d b (.inl i) :=
    gammaFront d b p v ho i
  simp_rw [hx] at ht
  have hh := add_left_cancel ht
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at hh
  have hs (j : S) : mixedLog d b p v (.inr (.inr j)) = plainLog d b (.inr (.inr j)) :=
    gammaScalar d b p v ho j
  simp_rw [hs] at hh
  exact add_right_cancel hh

/-- The common depth coefficient is unchanged separately in each block.
W is arbitrary, so this also covers every prefix width. -/
theorem blockGamma (ho : ordered d b) (W : ℝ) (h : Option S) :
    (∑ j : Coord n S, if block j = h then W + mixedLog d b p v (.inr j) else 0) =
     ∑ j : Coord n S, if block j = h then W + plainLog d b (.inr j) else 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  cases h with
  | none => simp [block,sum_add_distrib,symGamma d b p v ho]
  | some s => simp [block,mixedLog,plainLog,gammaScalar d b p v ho]

/-- The centered weight kills the entire width term. The remaining
embedding sum is the numerator of the actual graphFlag. -/
theorem centeredCost (W : ℝ) :
    (∑ j : Coord n S, w d b p v j * (W + mixedLog d b p v (.inr j))) =
      Module.finrank ℚ E * graphFlag d b p v := by
  have hn : (Module.finrank ℚ E : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hw : (∑ j : Coord n S, w d b p v j * W) = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [w,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero]
    exact cancel_shift _ _ _
  simp only [mul_add,sum_add_distrib,hw,zero_add]
  rw [graphFlag, mul_div_cancel₀ _ hn]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mixedLog
#print axioms Erdos366.Skeleton.Neutral.plainLog
#print axioms Erdos366.Skeleton.Neutral.symGamma
#print axioms Erdos366.Skeleton.Neutral.blockGamma
#print axioms Erdos366.Skeleton.Neutral.centeredCost
