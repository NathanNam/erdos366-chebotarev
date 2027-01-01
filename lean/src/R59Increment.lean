import R59Sum
import R59Full
import R59Actual

namespace Erdos366.Rear
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Beal.Cone
open Erdos366.Prices Erdos366.Prices.Interp Erdos366.Empirical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {I D K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {Z : I → Type} {B : I → Finset Plane} {k : ℕ} {h : D → Fin (k+1)}
variable {X Y : Type}
variable [Fintype I] [Fintype D] [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]
variable [Nonempty D] [Fintype X]

def whole (P : PlanePrice v) (a : Plane) (L : Layout Plane X)
    (g : D → ∀ i, Z i) (B : I → Finset Plane) (S : D → X → K) : ℝ :=
  P.real (arrange a L D Z B) (attach g B S)

def restricted (P : PlanePrice v) (a : Plane) (L : Layout Plane X)
    (g : D → ∀ i, Z i) (B : I → Finset Plane) (S : D → X → K)
    (h : D → Fin (k+1)) : ℝ :=
  P.real ((arrange a L D Z B).pow k) (slice read k h (attach g B S)) / k

/-- Spectral 4610–4614. The fully recorded price increment for a
histogram is no larger per copy than for the full product alphabet. -/
theorem increment (P : PlanePrice v) (a b : Plane) (g : D ≃ (∀ i, Z i))
    (B : I → Finset Plane) (hk : 0 < k) (hh : (wordsOf h).Nonempty) :
    restricted P a (Layout.atom b D) g B (unitBody D K) h - projected P a b h ≤
      whole P a (Layout.atom b D) g B (unitBody D K) - twoSite P a b D := by
  have hu : whole P a (Layout.atom b D) g B (unitBody D K) =
      twoSite P a b D + ∑ i, fee a b Z B i := by
    rw [whole,attach_unit]
    change (P.val (layout a b D Z B) _).unbotD 0 = _
    rw [full_price,WithBot.unbotD_coe]
  rw [hu,add_sub_cancel_left,restricted,attach_unit]
  change cost P a b g B Finset.univ h / k - projected P a b h ≤ _
  unfold projected
  rw [← sub_div,div_le_iff₀' (Nat.cast_pos.mpr hk), sub_le_iff_le_add']
  exact cost_le P a b g B _ hh

end
end Erdos366.Rear
