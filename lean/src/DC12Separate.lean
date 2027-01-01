import DC12Gaps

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

theorem completion_gap {x : Fin (size G (budget J P e k)) → Fin (k+1) → ℝ}
    {t : Fin (size G (budget J P e k)) → ℝ} (good : Good G L C e R)
    (hc : 0 ≤ C) (all : ∀ i, i ∈ J)
    (ok : ∀ i s, Pattern left width C (P i s)) (blank0 : ∀ i, P i 0 = []) (he : 0 < e)
    (place : Positions G L R x t)
    (a : Fin G) (j : Fin (G^2)) (s : Fin (k+1)) (h : Pair β E → ℝ) (hh : ∀ i, 0 ≤ h i)
    {K : Type} {c : β → ℝ} {A : K → List (Raw (size G (budget J P e k)) β E)}
    (pos : ∀ l, 0 < c l) (small : ∀ l, |log (c l)| ≤ (G:ℝ)/2)
    (old : ∀ u, ∀ r ∈ A u, Local G r.2)
    (history : ∀ u, ∀ r ∈ A u, earlier J P R e a s r.1) :
    Separate G c (fun u => (A u).map (shift t))
      ((entries J P (cumulative P R) e k Fin.val a j s h hh).map (shift t)) :=
  gap_install pos small place.2.1 old (fun _ hr => entries_local good hc ok blank0 he hr)
    (fun u r hr _ hq => after_entry all he (history u r hr) hq)

end
end Erdos366.GroupOrder
