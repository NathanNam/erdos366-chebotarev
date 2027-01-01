import CN11Loss
namespace Erdos366.RestoreGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
open scoped Classical
open Set Filter NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.ProbeCalculus.Internal (Ctx Raw)
open Erdos366.SplitDigits Erdos366.BatchGate Erdos366.DigitPrice
attribute [local instance] Erdos366.Columns.library_profiles
attribute [local instance] OAI.NumberTheory.Beal.Cone.costs
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
    {Z : ScaledModel v κ} {Ω : World Z.series} {I : Sector}
local notation "p" => v.resPrime.val
open Erdos366.MarkerGate Erdos366.RegisterGate
open Erdos366.BaseChange Erdos366.TapPrice Erdos366.LeafScale
open Erdos366.RemovalGate Erdos366.ShadowGate
variable {β K : Type} [Fintype K] {G : ℕ}
    {P Q : Z.ι → Type} [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    [∀ i, Finite (Q i)] [∀ i, Nonempty (Q i)]
    {Γ : Ctx Z.series P} {Δ : Ctx Z.series Q}
    {tag : β → Sector} {c : β → ℝ} {ε t : ℝ} {R : List (Entry β E)}

/-- The new and old bounds are M' and M in Spectral. Combining them
avoids naming the latter when the older list is empty. -/
def Earlier (G : ℕ) (M : ℝ) (c : β → ℝ) (ε : ℝ) (r : Entry β E) :=
  r.height ≤ marker G ∧ ∀ u ∈ bandOf c ε r, M * Real.exp G ≤ u

def lost (q G : ℕ) (R : List (Entry β E)) (r : Entry β E) :=
  if r.aut ∈ used R r.leaf then slack G q else 0

def fee (q G : ℕ) (R : List (Entry β E)) (tag : β → Sector) (ε : ℝ)
    (r : Entry β E) :=
  (tag r.leaf).mass * min r.height (lost q G R r) * (Real.log (r.hi/r.lo) + 2*ε)

theorem loss_range {q : ℕ} (hq : q.Prime) (G : ℕ)
    (R : List (Entry β E)) (r : Entry β E) :
    0 ≤ lost q G R r ∧ lost q G R r ≤ slack G q := by
  unfold lost
  split <;> simp [slack_nonneg G hq]

theorem no_overlap {q : ℕ} (G : ℕ) (r : Entry β E)
    (h : r.aut ∉ used R r.leaf) :
    fee q G R tag ε r = 0 := by
  simp [fee,lost,h,min_eq_right r.floor]

theorem fee_le {q : ℕ} (hq : q.Prime) (G : ℕ) (r : Entry β E) (he : 0 ≤ ε) :
    fee q G R tag ε r ≤
      (tag r.leaf).mass * slack G q * (Real.log (r.hi/r.lo) + 2*ε) := by
  have h : 0 ≤ Real.log (r.hi/r.lo) :=
    Real.log_nonneg ((one_le_div r.pos).mpr r.order)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ?_) (by positivity)
  · exact (min_le_right ..).trans (loss_range hq G R r).2
  · exact (tag r.leaf).mass_pos.le

end
end Erdos366.RestoreGate
