import SK154Pad
import SK154Support
import SK154Square
namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
open Erdos366.GraphFit Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

/-- Complete every padding by choosing support *after* forming each integral
matrix. This transfers the two limits from the original column coordinates. -/
theorem realizePadding (W : Family E) (Y : System E (Module.finrank ℚ E) n)
    (t : (E →ₐ[ℚ] ℂ) → P → ℝ) (hD : d.Regular) (hw : Wdata x y W)
    (hy : d.ExactFamily Y W) (hxy : Nonrational x y) (he : Even n)
    (G : ℕ → Erdos366.DMap.Padding d)
    (hscale : ∀ (i : ↥d.positiveMass) (τ : E →ₐ[ℚ] ℂ),
      Tendsto (fun k : ℕ => Real.exp (-(k:ℝ) - scaledMass d (.inl i)) *
        ‖τ ((G k).scale i.val)‖) atTop (𝓝 (t τ i.val)))
    (hforms : ∀ (τ : E →ₐ[ℚ] ℂ) (w : Coord n S → ℂ),
      Tendsto (fun k : ℕ => Real.exp (-2 * (k:ℝ)) * Erdos366.DMap.graphSq d (G k) τ w)
        atTop (𝓝 (dualSquare (unhexCol w)))) :
    ∃ s, Realizes d W Y t s := by
  let b := fun k => makeStage d W Y (G k)
  choose pr hpr using fun k =>
    stage_support d (b k) hD hw hy (makeStage_pad d W Y (G k)) hxy he
  let s : ℕ → Stage d := fun k => { b k with pr := pr k }
  refine ⟨s, ⟨fun k => rfl, fun k => rfl, fun k => makeStage_pad d W Y (G k),
    fun k => makeStage_order d W Y (G k), hpr, hscale, ?_⟩⟩
  intro τ w
  have h := hforms τ (hexCol w)
  rw [unhex_hex] at h
  apply h.congr'
  filter_upwards with k
  exact congrArg (fun z : ℝ => Real.exp (-2 * (k:ℝ)) * z)
    (stageSquare d (s k) (G k) (makeStage_pad d W Y (G k)) (fun _ => rfl)
      (makeStage_aux d W Y (G k)) τ w).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.realizePadding
