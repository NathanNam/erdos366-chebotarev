import V19Image
import V19Target

namespace Erdos366.FiniteImage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer

open Erdos366.Flag
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {ι : Type} {m : ℕ} (τ : ι → Layer.Slot p E) (q : ι → ℕ)
    (P : ℕ) (a : ι → Fin m → (prism p).R E) (F : Coordinates p E m)
    (u : Fin m → Tilt p) (x : Tilt p)

def scaledRows : Col ((prism p).R E) m →ₗ[(prism p).R E] targetQuot τ q x :=
  slice (requests (parameter τ) (rowMap a) q) P (cutoff p ((prism p).R E) x)

def inputMap :=
  F.toLinearMap.comp (taps (fun j => cutoff p ((prism p).R E) (u j)))

/-- Image in the truncated target after imposing the taps, as a
submodule on the actual labelled occurrences. -/
def available := LinearMap.range ((scaledRows τ q P a x).comp (inputMap F u))

theorem jet_length [Fintype ι] (hx : x ≠ 0) :
    (∃ c, RRefined (prism p) (algebraMap (prism p).A ((prism p).R E))
      (available τ q P a F u x) c) ∧
    (∃ d, RRefined (prism p) (algebraMap (prism p).A ((prism p).R E))
      (factorQuot (requests (parameter τ) (corrected a F u) q)
        P (cutoff p ((prism p).R E) x)) d) ∧
    aLength p ((prism p).R E) (available τ q P a F u x) + finiteCost τ q P a F u x =
      nu p x * ∑ i, (q i:ℝ) := by
  let _ := slot_finite (prism p) E
  obtain ⟨hc,hd,he⟩ := image_subtraction
    (requests (parameter τ) (corrected a F u) q) P
    (cutoff p ((prism p).R E) x) (target_refined τ q x hx)
  exact ⟨hc,hd,he.trans (target_length τ q x hx)⟩

end
end Erdos366.FiniteImage
