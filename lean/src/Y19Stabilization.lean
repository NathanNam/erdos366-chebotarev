import Y19Orders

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

/-- Spectral 7994–7998, in the finite aligned presentation.
The order profile is on original frequencies, before alignment.
The bands need not be disjoint for this additive formula. -/
theorem stabilization (hs : ∀ i, IsBand (s i)) (hw : ∀ j, 0 ≤ w j)
    (hb : ∀ i, Independent (τ i) (fun k j => (a i k j : E))) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 0 < P → ∀ H : ℝ,
      C * (1 + (-Real.log ‖(P:ℂ_[p])‖)) < H →
      (∑ i, ∫ u in s i, realCost (τ i) (q i) P (a i) F (fun j => u*w j) (u*H) / u^2) =
      (∑ i, ∫ u in s i,
        signedCost (τ i) (q i) F (fun k j => (a i k j : E)) (fun j => u*w j) / u^2) +
      (-Real.log ‖(P:ℂ_[p])‖) * ∫ t : ℝ, qtot τ q s t / t^2 := by
  rw [total_orders τ q s hs]
  exact integrated_stabilization τ q a F s w hs hw hb

end
end Erdos366.Bands
