import SK223Slope
import SK183MinHeight

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open OAI.NumberTheory.Beal.NeutralSubstitution
open OAI.NumberTheory.Transcendence.Arith.Gauge
open scoped Pointwise

omit [IsGalois ℚ E] in
/-- Matching uses only the line, even for a mark with a zero coordinate. -/
theorem equal225 (x y : E) {z w : Row E} (hz : z ≠ 0) (hw : w ≠ 0)
    (he : E ∙ z = E ∙ w) (D : Mesh) (s ρ : ℝ) :
    matching223 x y (z 0) (z 1) D s ρ = matching223 x y (w 0) (w 1) D s ρ := by
  have hm : w ∈ E ∙ z := by
    rw [he]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
  have hn : a ≠ 0 ∧ z ≠ 0 := by
    refine ⟨?_,hz⟩
    rintro rfl
    exact hw (ha.symm.trans (zero_smul _ _))
  have h (u v : E) : z 0 * u = z 1 * v ↔ w 0 * u = w 1 * v := by
    rw [← ha, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_assoc, mul_assoc, mul_right_inj' hn.1]
  apply congrArg mean
  funext v
  rcases v with v | v
  · rfl
  exact if_congr (h _ _) rfl rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.equal225
