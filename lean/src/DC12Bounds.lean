import DC12Steps
import DC12Run
import DA12Schedule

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

theorem pattern_local (good : Good G L C e R)
    (ok : ∀ i s, Pattern left width C (P i s)) {i : Pair β E}
    {s : Fin (k+1)} {r : Entry β E} (hr : r ∈ P i s) : Local G r := by
  obtain ⟨h,_,b⟩ := (ok i s).2 r hr
  have ub : C ≤ top k L := by
    obtain ⟨v,w⟩ := good.2.2.1 s
    linarith only [v,w,good.1,Nat.cast_nonneg (α:=ℝ) e]
  change 0 < log r.lo at h
  change log r.lo + log (r.hi/r.lo) ≤ C at b
  rw [log_div (r.pos.trans_le r.order).ne' r.pos.ne'] at b
  refine ⟨?_,?_⟩
  · linarith only [h,Nat.cast_nonneg (α:=ℝ) G]
  · linarith only [b,ub,good.2.1]

theorem active_width (good : Good G L C e R) (hc : 0 ≤ C)
    (ok : ∀ i s, Pattern left width C (P i s)) (blank0 : ∀ i, P i 0 = []) (he : 0 < e)
    {b : Pair β E × Piece} (hb : b ∈ active P (cumulative P R) e k) :
    0 < span b.2 ∧ span b.2 ≤ top k L := by
  obtain ⟨δ,pos,info⟩ := full_pool hc (ok b.1)
  obtain ⟨_,_,_,_,widths,_⟩ := info (cumulative P R b.1) e k he (first good blank0 b.1)
    (increment good hc ok he b.1) k le_rfl
  obtain ⟨lo,hi⟩ := widths b.2 hb
  have eq := balance P R b.1 (Fin.last k)
  rw [Fin.val_last] at eq
  have bound := (good.2.2.1 (Fin.last k)).2
  have nonneg := (pattern_total hc (ok b.1 (Fin.last k))).1
  exact ⟨pos.trans_le lo,by linarith only [hi,eq,bound,nonneg]⟩

theorem filler_local (good : Good G L C e R) (hc : 0 ≤ C)
    (ok : ∀ i s, Pattern left width C (P i s)) (blank0 : ∀ i, P i 0 = []) (he : 0 < e)
    {i : Pair β E} {p : Piece} (hb : (i,p) ∈ active P (cumulative P R) e k)
    {h : ℝ} (hh : 0 ≤ h) : Local G (filler i h hh p) := by
  obtain ⟨pos,bound⟩ := active_width good hc ok blank0 he hb
  change -((G:ℝ)/2) ≤ log 1 ∧ log (exp (max 0 (span p))) ≤ (G:ℝ)/2
  rw [log_one,log_exp,max_eq_right pos.le]
  exact ⟨neg_nonpos.mpr (by positivity),bound.trans good.2.1⟩

end
end Erdos366.GroupOrder
