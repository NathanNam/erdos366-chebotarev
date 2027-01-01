import AA19Data

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.Flag Erdos366.Bands
open Erdos366.Columns Erdos366.Diagonal
variable [Fintype β] [Fintype γ] (A : Family p β) (pad : Bool) (c : ℝ → γ)
    {E : Type} [Field E] [NumberField E] {m : ℕ}
variable [IsGalois ℚ E] (g : β → Fontaine.Branch p E) (q : β → ℕ)
  (a : β → Fin m → 𝓞 E) (F : Coordinates p E m) (w : Fin m → ℝ) (P : ℕ) (H : ℝ)
open Erdos366.Transport

/-- Spectral 7994–7999 on the specified [1,p) with the original integral
rows. The two costs use the aligned pairs at u. No cells or lists,
integrability assumption, or precision parameter are input. -/
theorem original_stabilization (hf : Free A g a) (hw : ∀ j, 0 ≤ w j) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 0 < P → ∀ H : ℝ,
      C * (1 + (-Real.log ‖(P:ℂ_[p])‖)) < H →
      (∫ u in base p, truncation A g q a F w P H u / u^2) =
        (∫ u in base p, Transport.cost (data A g q a hf) F w u / u^2) +
        (-Real.log ‖(P:ℂ_[p])‖) * ∫ t : ℝ, mass A q t / t^2 := by
  let color := fun _ : ℝ => ()
  have hc : ∀ y, MeasurableSet {u | color u = y} := by
    rintro ⟨⟩
    simp [color]
  obtain ⟨C,hC,h⟩ := stabilization (slot (γ := Unit) A false g) (entries A false q)
    (entries A false a) F (piece color) w (band_piece hc) hw (independent_cells A g a hf)
  refine ⟨C,hC,fun P hP H hH => ?_⟩
  rw [(trunc_integral A false color g q a F w P H hc).2,
    volume_integral A color g q a F w hf hc,← original_orders A false color g q]
  exact h P hP H hH

end
end Erdos366.Cells
