import Y19Final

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
theorem band_image {s : Set ℝ} (hs : IsBand s) {c : ℝ} (hc : 0 < c) :
    IsBand ((fun u => c*u) '' s) := by
  obtain ⟨a,ha,h₁⟩ := hs.lower
  obtain ⟨b,h₂⟩ := hs.upper
  refine ⟨(mul_me hc).measurableSet_image' hs.measurable,
    ⟨c*a,mul_pos hc ha,?_⟩,⟨c*b,?_⟩⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact mul_le_mul_of_nonneg_left (h₁ hu) hc.le
  · rintro _ ⟨u,hu,rfl⟩
    exact mul_le_mul_of_nonneg_left (h₂ hu) hc.le

theorem order_integral {β : Type} [Fintype β] (A : β → Set ℝ)
    (hA : ∀ i, IsBand (A i)) (q : β → ℕ) :
    (∫ t : ℝ, (∑ i, (A i).indicator (fun _ => (q i:ℝ)) t) / t^2) =
      ∑ i, (q i : ℝ) * width (A i) := by
  have e : (fun t : ℝ => (∑ i, (A i).indicator (fun _ => (q i:ℝ)) t) / t^2) =
      fun t => ∑ i, (A i).indicator (fun u => (q i:ℝ)/u^2) t := by
    funext t
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : t ∈ A i <;> simp [hi]
  rw [e,integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator (hA i).measurable,width_eq (hA i),← integral_const_mul]
    simp only [mul_one_div]
  · intro i _
    exact (band_integrable (hA i) _ (continuous_const (y := (q i:ℝ)))).integrable_indicator
      (hA i).measurable
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {α : Type} [Fintype α] {ι : α → Type} [∀ i, Fintype (ι i)] {m : ℕ}
    (τ : ∀ i, ι i → Layer.Slot p E) (q : ∀ i, ι i → ℕ)
    (a : ∀ i, ι i → Fin m → 𝓞 E) (F : Coordinates p E m)
    (s : α → Set ℝ) (w : Fin m → ℝ)

def qtot (t : ℝ) : ℝ :=
  ∑ i, ∑ k, ((fun u => (p.val : ℝ)^(τ i k).1 * u) '' s i).indicator (fun _ => (q i k:ℝ)) t

omit [NumberField E] [IsGalois ℚ E] in
theorem total_orders (hs : ∀ i, IsBand (s i)) :
    (∫ t : ℝ, qtot τ q s t / t^2) = ∑ i, originalOrders (τ i) (q i) (s i) := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  let A := fun z : Σ i, ι i => (fun u => (p.val : ℝ)^(τ z.1 z.2).1 * u) '' s z.1
  have hA : ∀ z, IsBand (A z) := fun z => band_image (hs z.1) (zpow_pos hp _)
  simpa only [Fintype.sum_sigma,qtot,originalOrders,A] using
    order_integral A hA (fun z => q z.1 z.2)

end
end Erdos366.Bands
