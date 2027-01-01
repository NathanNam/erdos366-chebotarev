import Y19Cost
import Y19Continuity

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
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {α : Type} [Fintype α] {ι : α → Type} [∀ i, Fintype (ι i)] {m : ℕ}
    (τ : ∀ i, ι i → Layer.Slot p E) (q : ∀ i, ι i → ℕ)
    (a : ∀ i, ι i → Fin m → 𝓞 E) (F : Coordinates p E m)
    (s : α → Set ℝ) (w : Fin m → ℝ)

omit [Fintype α] in
theorem integrable_piece {i : α} (hs : IsBand (s i)) (P : ℕ) (H : ℝ) :
    IntegrableOn (fun u => realCost (τ i) (q i) P (a i) F (fun j => u*w j) (u*H) / u^2) (s i) :=
  band_integrable hs _ ((realContinuous (τ i) (q i) P (a i) F).comp
    (show Continuous (fun u : ℝ => ((fun j => u*w j), u*H)) from by fun_prop))

/-- Spectral 8078–8094 for finite aligned lists. The final coefficient
uses ordinary order masses on the original, dilated frequency pieces. -/
theorem integrated_stabilization (hs : ∀ i, IsBand (s i)) (hw : ∀ j, 0 ≤ w j)
    (hb : ∀ i, Independent (τ i) (fun k j => (a i k j : E))) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 0 < P → ∀ H : ℝ,
      C * (1 + (-Real.log ‖(P:ℂ_[p])‖)) < H →
      (∑ i, ∫ u in s i, realCost (τ i) (q i) P (a i) F (fun j => u*w j) (u*H) / u^2) =
      (∑ i, ∫ u in s i,
        signedCost (τ i) (q i) F (fun k j => (a i k j : E)) (fun j => u*w j) / u^2) +
      (-Real.log ‖(P:ℂ_[p])‖) * ∑ i, originalOrders (τ i) (q i) (s i) := by
  obtain ⟨C,hC,he⟩ := pointwise_family τ q a F s w hs hw hb
  refine ⟨C,hC,?_⟩
  intro P hP H hH
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← recover_orders _ _ (hs i)]
  have hc := (signed_laws (τ i) (q i) F _ (hb i)).2.2.2.1
  exact integral_extra (hs i) _ (hc.comp (show Continuous (fun u : ℝ => (fun j => u*w j))
    from by fun_prop)) _ _ (he P hP H hH i)

end
end Erdos366.Bands
