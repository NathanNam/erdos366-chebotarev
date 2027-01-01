import DC12Separate

namespace Erdos366.GroupOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
open NumberField
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts
open Erdos366.UniformStep (width)
variable {β E : Type} [Field E] [NumberField E] {G H : ℕ}
open Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.SplitDigits Erdos366.BatchGate Erdos366.RunFactors
open Erdos366.UniformStep (pad grain log_large Separate)
variable {C L : ℝ} {k e : ℕ}
  {P : Pair β E → Fin (k+1) → List (Entry β E)} {J : List (Pair β E)}
  {R : Circles k → ℝ} {m : Circles k → ℕ}

/-- Simultaneous phases, translations and the consequences at
each supplied split completion prime, for every level and choice.
Prime conditions are local to the particular symbol. -/
def Placed (G : ℕ) (J : List (Pair β E)) (P : Pair β E → Fin (k+1) → List (Entry β E))
    (R : Circles k → ℝ) (e : ℕ)
    (x : Fin (size G (budget J P e k)) → Fin (k+1) → ℝ)
    (t : Fin (size G (budget J P e k)) → ℝ) :=
  Together G J P (cumulative P R) e k Fin.val (fun s => R (some s)) x ∧
  Positions G (log G) R x t ∧
  ∀ (a : Fin G) (j : Fin (G^2)) (s : Fin (k+1)) (h : Pair β E → ℝ)
    (hh : ∀ i, 0 ≤ h i) (p : ℕ), R (some s) = log p → p.Prime →
      Split E p → Nonempty (PPlace E p) →
    let B := (entries J P (cumulative P R) e k Fin.val a j s h hh).map (shift t)
    Closing G (top k (log G)) p B ∧
      ∃ u : β → Erdos366.DigitPrice.Multiplier E,
        Slot G (top k (log G)) p B u ∧ ∀ l, ((u l).value : E) = (p:E)

end
end Erdos366.GroupOrder
