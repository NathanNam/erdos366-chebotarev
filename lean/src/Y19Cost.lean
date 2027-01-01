import Y19Integral
import Y19Width

namespace Erdos366.Bands
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Diagonal Erdos366.Sep

open MeasureTheory
theorem integral_extra {s : Set ℝ} (hs : IsBand s) (g : ℝ → ℝ) (hg : Continuous g)
    (c : ℝ) (f : ℝ → ℝ) (hf : ∀ u ∈ s, f u = g u + c) :
    (∫ u in s, f u / u^2) = (∫ u in s, g u / u^2) + c * width s := by
  have h : IntegrableOn (fun u : ℝ => c * (1 / u^2)) s := (width_finite hs).const_mul c
  rw [width_eq hs,← integral_const_mul,← integral_add (band_integrable hs g hg) h]
  apply setIntegral_congr_fun hs.measurable
  intro u hu
  dsimp only
  rw [hf u hu,add_div,mul_one_div]

variable {p : Nat.Primes} {E : Type} [Field E]
  {ι : Type} [Fintype ι] (τ : ι → Layer.Slot p E) (q : ι → ℕ)

/-- Each occurrence is charged on its own original frequency set. -/
def originalOrders (s : Set ℝ) :=
  ∑ k, (q k : ℝ) * width ((fun u => (p.val : ℝ)^(τ k).1 * u) '' s)

theorem recover_orders {s : Set ℝ} (hs : IsBand s) (P : ℕ) :
    addCost τ q P * width s = (-Real.log ‖(P:ℂ_[p])‖) * originalOrders τ q s := by
  unfold addCost originalOrders
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hp : 0 < (p.val:ℝ) := by exact_mod_cast p.property.pos
  rw [width_dilate hs (zpow_pos hp (τ i).1),zpow_neg]
  ring

end
end Erdos366.Bands
