import AI21Columns

namespace Erdos366.HeadBlock
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open scoped Classical
open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Global366 Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Erdos366.GraphLift
variable {p : Nat.Primes} {E ι : Type} [Field E] {m k : ℕ}
  (τ : ι → Layer.Slot p E) (q : ι → ℕ) (F : Coordinates p E k)
  (c : ι → Fin k → E) (z : ι → Fin m → E)
  [Fintype ι]
  [NumberField E] [IsGalois ℚ E]
  (h : Independent τ c)

/-- A separation price that does not depend on the depths or the frequency. -/
def price (h : Independent τ c) : ℝ :=
  depthCost (silent p E m) (body τ q F c h) z

theorem mul_gap {U w M u : ℝ} (hu : 1 ≤ u) (hw : w ≤ U)
    (hh : M ≤ U - w) : M + u*w ≤ u*U := by
  have hg := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hw)
  linarith only [hg,hh]

/-- Drop the earlier coordinates with no assigned rows. The later depths
can be unrelated, and are allowed to have either sign. -/
theorem peel (h : Independent τ c) (w : Fin k → ℝ) (U u : ℝ) (hu : 1 ≤ u)
    (hw : ∀ j, w j ≤ U) (hg : ∀ j, price τ q F c z h ≤ U - w j) :
    signedCost τ q (diagonal (LinearEquiv.refl _ (Col ((prism p).R E) m)) F)
      (together (layout m k) z c) (fun j => u * Fin.append (fun _ : Fin m => U) w j) =
      signedCost τ q F c (fun j => u * w j) := by
  apply (actual_cost τ q F c z _ u h).trans
  refine (split_at (silent p E m) (body τ q F c h) z (fun _ => U) w u
    (fun _ j => mul_gap hu (hw j) (hg j))).trans ?_
  exact (congrArg (· + localValue (body τ q F c h) w u)
    (silent_value (p := p) (E := E) (fun _ : Fin m => U) u)).trans (zero_add _)

theorem peel_shift (h : Independent τ c) (w : Fin k → ℝ) (U t u : ℝ) (hu : 1 ≤ u)
    (hw : ∀ j, t + w j ≤ U) (hg : ∀ j, price τ q F c z h ≤ U - (t + w j)) :
    signedCost τ q (diagonal (LinearEquiv.refl _ (Col ((prism p).R E) m)) F)
      (together (layout m k) z c)
      (fun j => u * Fin.append (fun _ : Fin m => U) (fun j => t + w j) j) =
      signedCost τ q F c (fun j => u * w j) + u * t * orderSum q := by
  rw [peel τ q F c z h (fun j => t + w j) U u hu hw hg]
  exact Split.translate (body τ q F c h) w u t

end
end Erdos366.HeadBlock
