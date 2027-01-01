import Y19Real
import Y19StableUniform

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
theorem band_total {α : Type} (s : α → Set ℝ) (hs : ∀ i, IsBand (s i)) (S : Finset α) :
    IsBand (⋃ i ∈ S, s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsBand.empty
  | insert i S _ ih =>
    rw [show (⋃ j ∈ insert i S, s j) = s i ∪ (⋃ j ∈ S, s j) by simp]
    exact (hs i).union ih

theorem band_integrable {s : Set ℝ} (hs : IsBand s) (f : ℝ → ℝ) (hf : Continuous f) :
    IntegrableOn (fun u => f u / u^2) s := by
  obtain ⟨a,ha,h₁⟩ := hs.lower
  obtain ⟨b,h₂⟩ := hs.upper
  have h : ContinuousOn (fun u => f u / u^2) (Icc a b) :=
    hf.continuousOn.div (continuousOn_id.pow 2)
      (fun _ hu => pow_ne_zero _ (ha.trans_le hu.1).ne')
  exact h.integrableOn_Icc.mono_set (fun _ hu => ⟨h₁ hu,h₂ hu⟩)
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {α : Type} [Fintype α] {ι : α → Type} [∀ i, Fintype (ι i)] {m : ℕ}
    (τ : ∀ i, ι i → Layer.Slot p E) (q : ∀ i, ι i → ℕ)
    (a : ∀ i, ι i → Fin m → 𝓞 E) (F : Coordinates p E m)
    (s : α → Set ℝ) (w : Fin m → ℝ)

/-- Uniform stabilization with the actual deficit, with no real extension as input. -/
theorem pointwise_family (hs : ∀ i, IsBand (s i)) (hw : ∀ j, 0 ≤ w j)
    (hb : ∀ i, Independent (τ i) (fun k j => (a i k j : E))) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 0 < P → ∀ H : ℝ,
      C * (1 + (-Real.log ‖(P:ℂ_[p])‖)) < H →
      ∀ (i : α) (u : ℝ), u ∈ s i →
        realCost (τ i) (q i) P (a i) F (fun j => u*w j) (u*H) =
          signedCost (τ i) (q i) F (fun k j => (a i k j : E)) (fun j => u*w j) +
            addCost (τ i) (q i) P := by
  obtain ⟨l,hl,h⟩ := (band_total s hs Finset.univ).lower
  obtain ⟨C,hC,h'⟩ := uniform_stable τ q a F w l hl hw hb
  refine ⟨C,hC,?_⟩
  intro P hP H hH i u hu
  have h₀ : l ≤ u := h (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_univ _,hu⟩⟩)
  exact h' P hP H hH i u h₀ (realCost (τ i) (q i) P (a i) F)
    (realContinuous ..) (realExact (τ i) (q i) P (a i) F)

end
end Erdos366.Bands
