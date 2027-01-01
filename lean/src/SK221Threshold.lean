import SK221Volume
import SK221Unit
import SK221MarkMesh
import SK200Main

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

theorem margin221 (W ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ δ ∈ Set.Ioo 0 b, (Real.exp δ - 1) * W < ε/2 := by
  have hc : Continuous (fun δ => (Real.exp δ - 1) * W) := by fun_prop
  have hh := (hc.tendsto 0).eventually (gt_mem_nhds
    (show (Real.exp 0 - 1) * W < ε/2 by simpa using half_pos hε))
  obtain ⟨b,hb,h⟩ := Metric.eventually_nhds_iff.mp hh
  refine ⟨b,hb, fun δ hδ => h ?_⟩
  simpa only [Real.dist_eq,sub_zero,abs_of_pos hδ.1] using hδ.2

omit [IsGalois ℚ E] in
theorem threshold221 (hn : 0 < n) (he : Even n) (hT : Wdata x y T)
    (hD : partition d D) {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∀ᶠ j : ℕ in atTop,
      let ρ := Real.exp δ
      let s := ρ^j
      let F := boxes221 d T D σ s ρ
      (∀ᶠ v in cofinite, F v = Box.std) ∧ (∀ v, (F v).UnitDet v) ∧
      (∀ v ∉ exceptions221 T, (F v).Exact v) ∧
      ∃ m, HasMean (localVol221 d T D σ s ρ) m ∧
        2*C + 2*s*(2/3) - s*ε/2 ≤ m := by
  obtain ⟨a,ha,h⟩ := available200 D (order221 D) (show 0 < ε/4 by positivity) (2*C)
  obtain ⟨b,hb,k⟩ := margin221 (flagMass T) ε hε
  have hmain : main200 D (order221 D) 1 = 4/3 := mesh221 d D hn he hD
  refine ⟨min a b,lt_min ha hb,fun δ hδ => ?_⟩
  have hρ := Real.one_lt_exp_iff.mpr hδ.1
  have hw := k δ ⟨hδ.1,lt_of_lt_of_le hδ.2 (min_le_right _ _)⟩
  filter_upwards [h δ ⟨hδ.1,lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩,
    bandWeight183 D hT hρ] with j hj ht
  have hs := pow_pos (Real.exp_pos δ) j
  refine ⟨away221 d T D σ hT _ _,unimodular221 d T D σ _ _,
    exactOutside221 d T D σ _ _,_,exactVol221 d T D σ hT hs hρ ht,?_⟩
  rw [hmain] at hj
  linarith only [hj,mul_lt_mul_of_pos_left hw hs]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.margin221
#print axioms Erdos366.Skeleton.Neutral.threshold221
