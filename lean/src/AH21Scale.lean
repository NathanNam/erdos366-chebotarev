import AH21Cell

namespace Erdos366.GraphLift
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open scoped Classical
open Erdos366.Flag
open Erdos366.Layer Erdos366.Bands Erdos366.Cells Erdos366.Columns
open OAI.NumberTheory.Beal.Profile
open Set MeasureTheory
variable {p : Nat.Primes} {E ι : Type} [Field E]

def sourceBand (p : Nat.Primes) (s : Set ℝ) (j : ℤ) :=
  (fun u => (p.val:ℝ)^j * u) '' s

theorem to_source {s : Set ℝ} (hs : IsBand s) (t : Layer.Slot p E) (x : E) :
    increment t x * width s =
      ∫ a in sourceBand p s t.1, (-Real.log ‖t.2 x‖) / a^2 := by
  have hp : 0 < (p.val:ℝ)^t.1 :=
    zpow_pos (show (0:ℝ) < p.val by exact_mod_cast p.property.pos) _
  have eq (S : Set ℝ) (hS : IsBand S) (b : ℝ) :
      (∫ a in S, b / a^2) = b * width S := by
    rw [width_eq hS,← integral_const_mul]
    simp only [mul_one_div]
  rw [sourceBand,eq _ (band_image hs hp),width_dilate hs hp,Flag.increment,zpow_neg]
  ring

variable [Fintype ι] (τ : ι → Layer.Slot p E) (q : ι → ℕ) {k : ℕ} (b c : ι → Fin k → E)

def sourceCost (s : Set ℝ) :=
  ∑ t ∈ occupied τ, ∫ a in sourceBand p s t.1,
    (-Real.log ‖t.2 (factorAt τ q b c t)‖) / a^2

theorem correction_source {s : Set ℝ} (hs : IsBand s) :
    (∫ u in s, correction τ q b c / u^2) = sourceCost τ q b c s := by
  have h : (∫ u in s, correction τ q b c / u^2) = correction τ q b c * width s := by
    rw [width_eq hs,← integral_const_mul]
    simp only [mul_one_div]
  rw [h,correction,Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => to_source hs t _

end
end Erdos366.GraphLift
