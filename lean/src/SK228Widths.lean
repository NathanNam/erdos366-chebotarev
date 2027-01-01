import SK212End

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


variable (p : Plan d G) (pr : Finset Nat.Primes) (l : ℕ) (D₀ : ℝ)

/-- Fee-weighted width for one actual coordinate. Only the last
summand of the alphabet is a reserve copy. -/
def chargeWidth228 (a : Fin p.A) (c : Alphabet d) : ℝ :=
  let wick := Sum.elim (fun _ => p.width a)
    (Sum.elim (fun _ => p.width a) (fun _ => p.width a - D₀)) c
  (Module.finrank ℚ E : ℝ) * (wick - Real.log (modulus pr l))

omit [IsGalois ℚ E] in
/-- The reserve deduction is counted once for each letter of the
current alphabet, independently at each priming position. -/
theorem positionWidth228 (a : Fin p.A) :
    (∑ c : Alphabet d, chargeWidth228 d p pr l D₀ a c) =
      (Fintype.card (Alphabet d) : ℝ) * Module.finrank ℚ E *
        (p.width a - Real.log (modulus pr l)) -
      (Fintype.card (Current d) : ℝ) * Module.finrank ℚ E * D₀ := by
  simp only [Alphabet, Letters, Tail, Current, chargeWidth228, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_sum, Nat.cast_add]
  ring

omit [IsGalois ℚ E] in
/-- Normalizing the full coordinate charge by priming positions gives
precisely the slope in the common-shift observable. -/
theorem totalWidth228 :
    (∑ a : Fin p.A, ∑ c : Alphabet d, chargeWidth228 d p pr l D₀ a c) / (p.A : ℝ) =
      shiftSlope187 (XZ d p) pr l (Fintype.card (Current d)) D₀ := by
  have hA : (p.A : ℝ) ≠ 0 := (Nat.cast_pos.mpr p.many).ne'
  simp only [positionWidth228, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    shiftSlope187, fee]
  change _ = (Fintype.card (Alphabet d) : ℝ) *
    ((Module.finrank ℚ E : ℝ) * ((∑ a, p.width a) / p.A - Real.log (modulus pr l))) -
      (Fintype.card (Current d) : ℝ) * Module.finrank ℚ E * D₀
  field_simp

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.chargeWidth228
#print axioms Erdos366.Skeleton.Neutral.positionWidth228
#print axioms Erdos366.Skeleton.Neutral.totalWidth228
