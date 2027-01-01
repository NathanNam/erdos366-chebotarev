import SK212GFactors
import SK212Deduct
import SK203Shift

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


open scoped BigOperators

omit [IsGalois ℚ E] in
theorem fixed212 (p₀ : ℕ → ℕ) (G : ℕ) (M : Rows d)
    (hm : Function.Bijective M.mulVec) :
    ∑ j, selectedWidth187 d p₀ G M j =
      -(Module.finrank ℚ E : ℝ) * reserveDepth d p₀ G * Fintype.card (Current d) := by
  unfold selectedWidth187
  rw [Finset.sum_sub_distrib,deduct212 d M hm,
    gammaFactors212 M hm (scaledMass d) (reserveDepth d p₀ G)]
  change _ = _ * (Fintype.card (Padded d ⊕ Coord n S) : ℝ)
  ring

variable {K I : Type} [Fintype K] [Fintype I]
    (r : Readings E (Alphabet d) G) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
    (l : ℕ) (M : Rows d) (word : Fin r.A ≃ (K → I))
    (W₀ : ℝ) (w : K → I → ℝ)

/-- Normalize by the number of words in the remaining factors, not
the total number of row indices. -/
def aggregate212 (a : Fin r.A) : ℝ :=
  ∑ j, (commonWidth187 E pr l word W₀ w a + selectedWidth187 d p₀ G M j)

omit [IsGalois ℚ E] in
/-- The mean slope required in the actual common shift estimate. -/
theorem mean212 (hm : Function.Bijective M.mulVec) (Z : Finset I)
    (hw : ∀ a, r.width a = W₀ + ∑ k, if word a k ∈ Z then -reserveDepth d p₀ G else 0)
    (hsum : ∀ k, ∑ i, w k i = -(Module.finrank ℚ E : ℝ) * reserveDepth d p₀ G * Z.card) :
    (𝔼 a, aggregate212 d r p₀ pr l M word W₀ w a) =
      shiftSlope187 r pr l (Fintype.card (Current d)) (reserveDepth d p₀ G) := by
  have hA : (r.A:ℝ) ≠ 0 := (Nat.cast_pos.mpr r.many).ne'
  simp only [aggregate212,Fintype.expect_eq_sum_div_card,Finset.sum_add_distrib,
    fixed212 d p₀ G M hm,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Fintype.card_fin,← Finset.mul_sum]
  rw [factorFee187 r pr l word W₀ (reserveDepth d p₀ G) Z w hw hsum,
    shiftSlope187,div_eq_iff hA]
  unfold Count
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fixed212
#print axioms Erdos366.Skeleton.Neutral.aggregate212
#print axioms Erdos366.Skeleton.Neutral.mean212
