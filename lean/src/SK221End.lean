import SK221Threshold
import SK221Bridge
import SK200End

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


open OAI.NumberTheory.Beal.NeutralSubstitution Global366.SymStep
open Erdos366.Skeleton.ShortRows Erdos366.DMap Global366.GainLink.Packet
open OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
/-- On every sufficiently late band the required pair exists or all
rows up to its target radius lie on a single line which already meets
the exponentially smaller ball. No count by Frobenius class is used. -/
theorem alternative221 (hn : 0 < n) (he : Even n) (hT : Wdata x y T)
    (hD : partition d D) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∀ᶠ j : ℕ in atTop,
      let ρ := Real.exp δ
      let s := ρ^j
      (∃ U, shortPair199 d T D σ s ρ ε U) ∨
        bad183 (boxes221 d T D σ s ρ) (s * (-(2:ℝ)/3 + ε)) (s * (-(2:ℝ)/3 - ε/2)) := by
  obtain ⟨C,hC⟩ := shortOrLine183 _ (exceptionsFinite221 T hT)
  obtain ⟨a,ha,h⟩ := threshold221 d T D σ hn he hT hD hε C
  refine ⟨a,ha,fun δ hδ => ?_⟩
  have hρ := Real.one_lt_exp_iff.mpr hδ.1
  filter_upwards [h δ hδ,bandWeight183 D hT hρ] with j hj hw
  obtain ⟨h₁,h₂,h₃,m,hm,hbound⟩ := hj
  have hs := pow_pos (Real.exp_pos δ) j
  have hh := hC _ h₁ h₂ h₃ hm (fun _ => le_rfl) (fun _ => le_rfl)
    _ (2/3) _ hs hε hbound
  rw [← neg_div] at hh
  exact hh.imp_left (fun ⟨B,hB⟩ => bridge221 d T D σ hs hρ hw B hB)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.alternative221
