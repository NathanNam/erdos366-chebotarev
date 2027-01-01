import UnfoldEnd

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail
open NumberField GainLink.Packet GainLink Finset MeasureTheory
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {M : ℕ}

namespace Reflection
variable (T : Slots K M) {D : Mesh} {x y : Prof K}

open Filter
open scoped Topology

def TwoPulseAt (M : ℕ) : Prop :=
  ∀ (X : ℕ → ℝ) (D : ℕ → Mesh), Tendsto X atTop atTop →
    (∀ n, 192 ≤ X n) → (∀ n, (D n).z 0 = 1) → (∀ n, (D n).z (D n).N = X n) →
    ∀ d : Pulse M, (∀ n, TableStep M (D n) (pulseTable d (X n))) →
      ∀ d' : Pulse M, (∀ n, TableStep M (D n) (pulseTable d' (X n))) →
        Tendsto (fun n => tablePair M (D n) (pulseTable d (X n)) (pulseTable d' (X n)))
          atTop (𝓝 0)

def FixedTestAt (M : ℕ) : Prop :=
  ∀ (X : ℕ → ℝ) (D : ℕ → Mesh), Tendsto X atTop atTop →
    (∀ n, 192 ≤ X n) → (∀ n, (D n).z 0 = 1) → (∀ n, (D n).z (D n).N = X n) →
    ∀ d : Pulse M, (∀ n, TableStep M (D n) (pulseTable d (X n))) →
      ∀ s : ℕ → ℝ → Prop, TableStep M grid (tableBit s) →
        (∀ n, TableStep M (D n) (tableBit s)) →
        Tendsto (fun n => tablePair M (D n) (pulseTable d (X n)) (tableBit s)) atTop (𝓝 0)

def TwoPulseLimits : Prop :=
  ∃ b : ℕ, ∀ M : ℕ, b ≤ M → M.Prime → TwoPulseAt M

def FixedTestLimits : Prop :=
  ∃ b : ℕ, ∀ M : ℕ, b ≤ M → M.Prime → FixedTestAt M

theorem at_split : TablePairs M ↔ TwoPulseAt M ∧ FixedTestAt M := by
  constructor
  · intro h
    exact ⟨fun X D ht hl h₀ h₁ d hd => (h X D ht hl h₀ h₁ d hd).1,
      fun X D ht hl h₀ h₁ d hd => (h X D ht hl h₀ h₁ d hd).2⟩
  · rintro ⟨hp, ht⟩ X D h l h₀ h₁ d hd
    exact ⟨hp X D h l h₀ h₁ d hd, ht X D h l h₀ h₁ d hd⟩

theorem prime_split : PrimeLimits ↔ TwoPulseLimits ∧ FixedTestLimits := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨⟨b, fun M hb hm => (at_split.mp (h M hb hm)).1⟩,
      ⟨b, fun M hb hm => (at_split.mp (h M hb hm)).2⟩⟩
  · rintro ⟨⟨a,hp⟩,⟨b,ht⟩⟩
    refine ⟨max a b, fun m h hm => at_split.mpr ?_⟩
    exact ⟨hp m ((le_max_left a b).trans h) hm, ht m ((le_max_right a b).trans h) hm⟩

open Sink Sink.Exchange.Census.Pivot Weighted93

theorem from_split (hc : PositiveComparison) (hp : TwoPulseLimits) (ht : FixedTestLimits)
    (scan : Predecessors200) :
    ¬∃ m : ℕ, 0 < m ∧ Nat.Full 2 m ∧ Nat.Full 3 (m+1) :=
  from_positive hc (prime_split.mpr ⟨hp,ht⟩) scan

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.at_split
#print axioms Reflection.prime_split
#print axioms Reflection.from_split
