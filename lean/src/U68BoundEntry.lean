import U68Bound
import U68Entry

namespace Erdos366.Product
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter MeasureTheory NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open Erdos366.Columns Erdos366.Action Erdos366.Cyclic Erdos366.Rho
open Erdos366.Sep Erdos366.Tile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (I : Sector)
variable {D : Type} [Finite D] [Nonempty D] {t : ℝ}
local notation "p" => v.resPrime.val

variable {T : ℝ}

/-- The endpoint bound for one enlarged reading at floor zero. No
information about the other arguments is required. -/
theorem entry_ub {Y : Type} {q : D → Y} {R : Family Z I D}
    (hT : 0 ≤ T) (h : Entry Z I D T Y q R) :
    (R 0 T).UB ⊥ (Asymptotic.const Z.U (I.mass * T * Real.log (Nat.card Y))) := by
  cases h with
  | tap q =>
    simpa only [add_zero] using tap_ub Z I hT (fun _ => q)
  | jet ι σ hκ hJ hn hl hm hj hb hi hu he q w hw =>
    obtain ⟨hf,hs,hc⟩ := rect_data hT hb
    exact jet_ub_card Z I ι σ hκ hJ hn hl hm hj hb hi hu hf hs hc (rect_ok hT hb he).2.2 w

variable {δ : Type} [Fintype δ] {Y : δ → Type} {q : ∀ r, D → Y r} {R : δ → Family Z I D}

/-- Spectral 7467–7474. Each lift is evaluated on the same datum D,
and the sum bound also applies to taps and the empty family. -/
theorem family_ub (hT : 0 ≤ T) (h : ∀ r, Entry Z I D T (Y r) (q r) (R r)) :
    (Finset.univ.sup fun r => R r 0 T).UB ⊥
      (Asymptotic.const Z.U (I.mass * T * ∑ r, Real.log (Nat.card (Y r)))) :=
  sum_ub Z I Y (fun r => R r 0 T) T (fun r => entry_ub Z I hT (h r))

theorem family_cost (hT : 0 ≤ T) (h : ∀ r, Entry Z I D T (Y r) (q r) (R r)) :
    (Finset.univ.sup fun r => R r 0 T).cost ≤
      Asymptotic.const Z.U (I.mass * T * ∑ r, Real.log (Nat.card (Y r))) := by
  simpa only [Read.cost_bot,zero_add] using (family_ub Z I hT h).cost

end
end Erdos366.Product
