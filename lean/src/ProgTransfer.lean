import ProgLimit
import ProgFinite
import ProgConvolution
import BandResidual

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Weighted93

variable {M : ℕ} [NeZero M]

def twoTarget (d e : Pulse M) :=
  ∑ χ : DirichletCharacter ℂ M, primeValue χ (fullPulse d) (fullPulse e)

def fixedTarget (d : Pulse M) (s : ℕ → ℝ → Prop) :=
  ∑ χ : DirichletCharacter ℂ M, primeValue χ (fullPulse d) (tableBit s)

def TwoValues (M : ℕ) [NeZero M] : Prop :=
  ∀ d e : Pulse M, Tendsto (twoPrime d e) atTop (𝓝 (twoTarget d e))

def FixedValues (M : ℕ) [NeZero M] : Prop :=
  ∀ (d : Pulse M) (s : ℕ → ℝ → Prop), TableStep M grid (tableBit s) →
    Tendsto (testPrime d s) atTop (𝓝 (fixedTarget d s))

theorem two_values_iff (hm : M.Prime) (hl : 2 < M) :
    OnTwo M (ContactTransfer (M:=M)) ↔ TwoValues M :=
  two_limit_iff hl twoPrime (fun d e _ h _ hd he => (two_finite hm hl d e h hd he).2)

theorem fixed_values_iff (hm : M.Prime) (hl : 2 < M) :
    OnTest M (ContactTransfer (M:=M)) ↔ FixedValues M :=
  fixed_limit_iff hl testPrime (fun d s _ h _ hd hg hs => (test_finite hm hl d s h hd hg hs).2)

def Large (F : ∀ M : ℕ, [NeZero M] → Prop) : Prop :=
  ∃ b : ℕ, ∀ (M : ℕ) [NeZero M], b ≤ M → M.Prime → F M

theorem real_eventual (A : ℕ → TestLaw → Prop) (F : ∀ M : ℕ, [NeZero M] → Prop)
    (h : ∀ {m : ℕ} [NeZero m], m.Prime → 2 < m →
      (A m (ContactTransfer (M:=m)) ↔ F m)) : EventuallyContact A ↔ Large F := by
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨max 3 b, ?_⟩
    intro m _ hM hp
    exact (h hp (by omega)).mp (hb m (by omega) hp)
  · rintro ⟨b,hb⟩
    refine ⟨max 3 b, ?_⟩
    intro m _ hM hp
    exact (h hp (by omega)).mpr (hb m (by omega) hp)

theorem real_iff : PrimeLimits ↔ Large TwoValues ∧ Large FixedValues := by
  rw [prime_iff_contact, real_eventual OnTwo TwoValues two_values_iff,
    real_eventual OnTest FixedValues fixed_values_iff]

theorem from_progressions (hc : PositiveComparison) (ht : Large TwoValues)
    (hf : Large FixedValues) (scan : Predecessors200) :
    ¬ ∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_positive hc (real_iff.mpr ⟨ht,hf⟩) scan

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms twoTarget
#print axioms fixedTarget
#print axioms TwoValues
#print axioms FixedValues
#print axioms two_values_iff
#print axioms fixed_values_iff
#print axioms Large
#print axioms real_eventual
#print axioms real_iff
#print axioms from_progressions
