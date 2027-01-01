import UnfoldSourceFrame
import Erdos366Reduction
import EnergyEnd

/-! Spectral 8.5, lines 12137–12151, at the symmetric-block target.
This is a target only. Its truth is never assumed as an input to itself. -/
namespace Erdos366.Register
open Global366 Global366.SlotEnergy Global366.GainLink Global366.GainLink.Packet
open Global366.RealLocal
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

/-- The two quantifiers over Y and t are after the presentation, with the
frame, positivity and conjugation laws imposed on positive-mass indices. -/
def s8_5 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E], Imaginary E →
    ∀ x y : E, Nonrational x y → ∀ T : Family E, Wdata x y T → SlotStable x y T →
    ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular →
    ∀ Y : System E (Module.finrank ℚ E) n, d.ExactFamily Y T →
    ∀ t : (E →ₐ[ℚ] ℂ) → P → ℝ, d.positiveBound t → d.PositiveStatement Y T t

/-- Exact interface tests. No proof of 8.5 or of Hypothesis A. -/
theorem matchesPositive : s8_5 = Erdos366Paper.HypothesisDPositive := rfl

def shortA (δ : ℝ) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E],
    (∀ φ : E →+* ℂ, ¬ComplexEmbedding.IsReal φ) →
    ∀ x y : E, Nonrational x y → ∀ T : Family E, Wdata x y T → Stable x y T →
      (∑' p, (sourceGain T p - sourceCost T p)) ≤ Rsource * projective x y + Asource / 2 + δ

theorem matchesA (δ : ℝ) : shortA δ = Erdos366Paper.HypothesisA δ := rfl

/-- Inspect the existing interfaces without composing them. -/
theorem firstSignature :
    (type_of% (@Global366.SlotEnergy.length_of_positive)) =
      (s8_5 → Erdos366Paper.HypothesisD) := rfl

theorem secondSignature :
    (type_of% (@Global366.SlotEnergy.length_iff)) =
      (Erdos366Paper.HypothesisD ↔ WeightedComparison) := rfl

theorem thirdSignature :
    (type_of% (@Global366.SlotEnergy.global_comparison)) =
      (WeightedComparison → Packets → LocalTransport → shortA 0.051) := rfl

end
end Erdos366.Register
