import SK278Pressure
import SK278Align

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


/-- A common long interval inside the symmetric block, with different
successful indices in that interval for each fixed conjugate. -/
theorem offRuns278 (hn : 0 < n) (he : Even n) (hx : Nonrational x y)
    (hT : Wdata x y T) (hst : Global366.GainLink.SlotStable x y T)
    (hD : partition d D) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (heps : (n:ℝ)*ε < η/2) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a,
      let ρ := Real.exp δ
      (∃ L : ℕ, ∀ B W : ℕ, ∃ t ≥ B, ∀ j ∈ Set.Icc t (t+W), ∀ g : Gal(E/ℚ),
        (∀ r : Gal(E/ℚ), r (x/y) = x/y → r (g (x/y)) = g (x/y)) →
          ∃ k ∈ Set.Icc j (j+L), element249 D (off249 x y D g) (ε/16) ρ k) →
      runs276 (fun j => 0 < j ∧ atBand d T D none σ η ρ j) := by
  obtain ⟨a,ha,A⟩ := run225 d T D σ hn he hx hT hst hD hη hε heps
  refine ⟨a,ha,?_⟩
  intro δ hδ ρ hm
  obtain ⟨L,hw⟩ := hm
  obtain ⟨K,hK⟩ := A δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (pressure278 d T D hn he hx hT hD (Real.one_lt_exp_iff.mpr hδ.1) hε)
  apply align278 hK (L := L)
  intro B W
  obtain ⟨t,ht,h⟩ := hw (max B N) W
  refine ⟨t,(max_le_iff.mp ht).1,fun j hj g => ?_⟩
  have hjN := (max_le_iff.mp ht).2.trans hj.1
  by_cases hf : ∀ r : Gal(E/ℚ), r (x/y) = x/y → r (g (x/y)) = g (x/y)
  · obtain ⟨k,hk,hg⟩ := h j hj g hf
    exact ⟨k,hk,fun hhigh => (hN k (hjN.trans hk.1) g hhigh).2 hg⟩
  exact ⟨j,⟨le_rfl,Nat.le_add_right ..⟩,fun hhigh => hf (hN j hjN g hhigh).1⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.offRuns278
