import DC12Sizes
import DC12Length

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

theorem thresholds (k e : ℕ) (C : ℝ) :
    ∀ᶠ G : ℕ in atTop, 0 < G ∧ 1 ≤ log G ∧ C+e+4 < (log G)^8 ∧
      2*((k:ℝ)+3)*9^9 ≤ log G := by
  filter_upwards [eventually_ge_atTop (1:ℕ),log_large 1,
    log_large (C+e+5),log_large (2*((k:ℝ)+3)*9^9)] with G hg hl hc hb
  have h : 1 ≤ (log G)^7 := one_le_pow₀ hl
  have le : log G ≤ (log G)^8 := by
    rw [show 8 = 7+1 from rfl, pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (zero_le_one.trans hl)
  exact ⟨hg,hl,by linarith only [hc,le],hb⟩

theorem size_real {f F : ℕ} (hg : 0 < G) (hf : f ≤ F) :
    (size G f:ℝ) ≤ (1+(F:ℝ))*(G:ℝ)^3 := by
  have h := (growth G f hg).trans (Nat.mul_le_mul_right (G^3) (Nat.add_le_add_left hf 1))
  exact_mod_cast h

end
end Erdos366.GroupOrder
