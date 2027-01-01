import AF21Cells

namespace Erdos366.Fibres
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Global366 Global366.Jet Erdos366.Layer
open OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Jets Erdos366.Sep
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable {ι : Type} {r m : ℕ}

open MeasureTheory OAI.NumberTheory.Beal.Profile
open Erdos366.Diagonal Erdos366.Primary Erdos366.Flag Erdos366.Bands
open Erdos366.Cells Erdos366.Depth
open scoped Classical
variable {β : Type} [Fintype β] (A : Family p β) (g : β → Fontaine.Branch p E)
  (q : β → ℕ) (pos : β → Fin m)

/-- The threshold is chosen from the original coordinate profiles.
The multiplier contributes exactly the same original order integral
for all choices of graph, dimension, basis and allowed taps. -/
theorem integral_graph (hf : Free A g (unitRows E pos)) (U : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 0 < P → ∀ H : ℝ, High p C P H →
      ∀ {r : ℕ} (X : Fin m → Fin r) (D : Fin m → Fin r → 𝓞 E), Function.Injective X →
      (∀ a, Outer X (D a)) → ∀ (F : Coordinates p E r) (w : Fin r → ℝ),
      (∀ j, 0 ≤ w j) → (∀ j, w j ≤ U) → ∀ hb : Free A g (graph pos X D),
      (∫ u in base p, truncation A g q (graph pos X D) F w P H u / u^2) =
        (∫ u in base p, Transport.cost (data A g q (graph pos X D) hb) F w u / u^2) +
        (-Real.log ‖(P:ℂ_[p])‖) * ∫ t : ℝ, Cells.mass A q t / t^2 := by
  obtain ⟨C,hC,he⟩ := uniform_graph (entries (γ := Unit) A false pos)
    (Cells.slot A false g) (entries A false q) (cells_distinct A g pos hf) U
  refine ⟨C,hC,?_⟩
  intro P hP H hH r X D hx ha F w hw hw' hb
  rw [(trunc_integral A false monochrome g q _ F w P H measurable_mono).2,
    volume_integral A monochrome g q _ F w hb measurable_mono,
    original_mass A false monochrome measurable_mono g q,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := band_piece measurable_mono i
  rw [← recover_orders _ _ hs]
  have hc := (signed_laws (Cells.slot A false g i) (entries A false q i) F _
    (independent_cells A g _ hb i)).2.2.2.1
  refine integral_extra hs _ (hc.comp (show Continuous (fun u : ℝ => (fun j => u*w j))
    from by fun_prop)) _ _ ?_
  intro u hu
  exact he P hP H hH i u hu.1.1.1 X D hx ha F w hw hw'

end
end Erdos366.Fibres
