import UnfoldPull
import UnfoldTableDef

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

/-- All objects in this statement are defined over integer labels, with no number field. -/
def TablePairs (M : ℕ) : Prop :=
  ∀ (X : ℕ → ℝ) (D : ℕ → Mesh), Tendsto X atTop atTop →
    (∀ n, 192 ≤ X n) → (∀ n, (D n).z 0 = 1) → (∀ n, (D n).z (D n).N = X n) →
    ∀ d : Pulse M, (∀ n, TableStep M (D n) (pulseTable d (X n))) →
      (∀ d' : Pulse M, (∀ n, TableStep M (D n) (pulseTable d' (X n))) →
        Tendsto (fun n => tablePair M (D n) (pulseTable d (X n)) (pulseTable d' (X n)))
          atTop (𝓝 0)) ∧
      (∀ s : ℕ → ℝ → Prop, TableStep M grid (tableBit s) →
        (∀ n, TableStep M (D n) (tableBit s)) →
        Tendsto (fun n => tablePair M (D n) (pulseTable d (X n)) (tableBit s)) atTop (𝓝 0))

def PrimeLimits : Prop :=
  ∃ b : ℕ, ∀ M : ℕ, b ≤ M → M.Prime → TablePairs M

theorem scale_limit {f g : ℕ → ℝ} (c : ℝ) (hc : c ≠ 0) (he : ∀ n, f n = c * g n) :
    Tendsto f atTop (𝓝 0) ↔ Tendsto g atTop (𝓝 0) := by
  constructor
  · intro h
    have hd := h.div_const c
    rw [zero_div] at hd
    exact hd.congr' (Eventually.of_forall fun n =>
      (congrArg (· / c) (he n)).trans (mul_div_cancel_left₀ _ hc))
  · intro h
    have hd := h.const_mul c
    rw [mul_zero] at hd
    exact hd.congr' (Eventually.of_forall fun n => (he n).symm)

end Reflection
end
end Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail
#print axioms Reflection.scale_limit
