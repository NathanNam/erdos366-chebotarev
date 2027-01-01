import DC12Sizes
import DC12Together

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

theorem increment (good : Good G L C e R) (hc : 0 ≤ C)
    (ok : ∀ i s, Pattern left width C (P i s)) (he : 0 < e)
    (i : Pair β E) (r : ℕ) (hr : r < k) : 1 ≤ step (cumulative P R i) e r := by
  let t : Fin k := ⟨r,hr⟩
  have d := (abs_le.mp (good.2.2.2 t)).1
  have a := (pattern_total hc (ok i t.castSucc)).1
  have b := (pattern_total hc (ok i t.succ)).2
  have p : (0:ℝ) < e := by exact_mod_cast he
  rw [step,le_div_iff₀ p]
  change 1*(e:ℝ) ≤ cumulative P R i t.succ.val - cumulative P R i t.castSucc.val
  rw [at_symbol,at_symbol]
  linarith only [good.1,d,a,b]

theorem tiled_grid (good : Good G L C e R) (hc : 0 ≤ C)
    (nd : J.Nodup) (all : ∀ i, i ∈ J)
    (ok : ∀ i s, Pattern left width C (P i s))
    (labels : ∀ i s, ∀ r ∈ P i s, (r.leaf,r.aut) = i)
    (blank0 : ∀ i, P i 0 = []) (he : 0 < e) :
    ∃ x, Together G J P (cumulative P R) e k Fin.val (fun s => R (some s)) x :=
  all_tiles G nd all hc ok labels he (first good blank0) (increment good hc ok he)
    (fun s => Nat.le_of_lt_succ s.isLt) (positive good hc) (balance P R)

end
end Erdos366.GroupOrder
