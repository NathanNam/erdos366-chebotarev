import SK170Price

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀) (M : ℕ) [NeZero M]
variable (F : JetRange (G := G) d p v M)

open Global366.GainLink.Packet
variable (pr : Finset Nat.Primes) (l : ℕ)

/- This difference cancels precisely the full price of the prefix
taps. The empty prime set in the second capacity sets log P to zero. -/
omit [IsGalois ℚ E] in
theorem capacityPrefix (m u : ℝ) :
    reducedCapacity d a id pr l m u =
      reducedCapacity d a id ∅ l m u +
        ((a.A:ℝ) * (batch G:ℝ) * (Fintype.card (Alphabet d) *
          (a.out.mass * Module.finrank ℚ E * Real.log (modulus pr l) * u))) /
            normalizer (XZ d a) := by
  have h0 : modulus ∅ l = 1 := by simp [modulus]
  simp only [reducedCapacity, h0, Nat.cast_one, Real.log_one, mul_zero, zero_mul, add_zero,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

variable (b : Stage d) (sys : WindowPrice.System E)

/-- Transfer a prefix saving into the actual prior bill, keeping the
full background subtraction and the original remainder. -/
theorem billCredit (z : ℝ)
    (h : (sys.W v.val a.κ₀).cost
        (reducedPrior (XZ d a) b.pr l (jetLoss d * (G:ℝ)^60) ((G:ℝ)^60)) ≤
      (sys.W v.val a.κ₀).cost (beforePrefixes d a) +
        (a.A:ℝ) * (batch G:ℝ) *
          (Fintype.card (Alphabet d) *
            (a.out.mass * (Module.finrank ℚ E : ℝ) * Real.log (modulus b.pr l) * (G:ℝ)^60)
              - a.out.mass * z)) :
    let m := jetLoss d * (G:ℝ)^60
    let u := (G:ℝ)^60
    reducedCapacity d a id ∅ l m u -
      ((sys.W v.val a.κ₀).cost (beforePrefixes d a) -
        (sys.W v.val a.κ₀).cost ((XZ d a).background.scale (usedFraction G m u))) /
          normalizer (XZ d a) + z - usedFraction G m u * (G:ℝ)^110 ≤
      priorBill d b a sys p v l := by
  have hn : 0 < normalizer (XZ d a) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr a.many) (batch_pos G)) a.out.mass_pos
  have hN : normalizer (XZ d a) = (a.A:ℝ) * (batch G:ℝ) * a.out.mass := rfl
  dsimp only [priorBill, reducedMean]
  rw [capacityPrefix d a b.pr l]
  rw [sub_le_sub_iff_right]
  have h' := div_le_div_of_nonneg_right h hn.le
  rw [mul_sub, ← mul_assoc _ a.out.mass z, ← hN, ← add_sub_assoc] at h'
  rw [sub_div, mul_div_cancel_left₀ _ hn.ne', add_div] at h'
  simp only [sub_div]
  linarith only [h']

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.capacityPrefix
#print axioms Erdos366.Skeleton.Neutral.billCredit
