import SK224Average
import SK224Pigeon
import SK183Small
import SK183ScalarBand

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


open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Transcendence.Arith.Gauge
variable (T : Family E) (D : Mesh) (i : S) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
/-- Spectral 8.6, scalar block. The areas may differ, as long as
even the smallest exceeds the demanded rate. Each prime retains
its own arithmetic label in every term of the proof. -/
theorem scalar224 {η : ℝ}
    (h : ∀ g : Gal(E/ℚ), delta d (some i) - η < area224 d D i g 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∃ gap : ℕ,
      ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap),
        0 < t ∧ atBand d T D (some i) σ η (Real.exp δ) t := by
  by_cases hs : delta d (some i) ≤ η
  · exact unitRows183 d T D i σ hs
  obtain ⟨g,_,hg⟩ := Finset.exists_min_image Finset.univ
    (fun g => area224 d D i g 1) Finset.univ_nonempty
  obtain ⟨M,hM,hg'⟩ := exists_between (h g)
  obtain ⟨r,hr,hr'⟩ := exists_between hM
  have hm : 0 < M := (sub_pos.mpr (lt_of_not_ge hs)).trans hM
  obtain ⟨a,ha,hA⟩ := areas224 d D i
    (show ∀ u, M < area224 d D i u 1 from fun u => hg'.trans_le (hg u (Finset.mem_univ u)))
  refine ⟨a,ha,fun δ hδ => ?_⟩
  let ρ := Real.exp δ
  have hp : 1 < ρ := Real.one_lt_exp_iff.mpr hδ.1
  obtain ⟨gap,hgaps⟩ := pigeon224 hδ.1 hr'
    (fun t => poleSum183 d D i σ (ρ^t) ρ / ρ^t)
    (average224 d D i σ hδ.1 hm.le (hA δ hδ))
  let C := |Real.log (discr E)| / Module.finrank ℚ E + 1
  have hd := sub_pos.mpr hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt hp).eventually
    (eventually_gt_atTop (C / (r - (delta d (some i) - η)))))
  refine ⟨gap,?_⟩
  filter_upwards [hgaps,eventually_ge_atTop N] with j hj hjN
  obtain ⟨t,ht,ht0,htp⟩ := hj
  refine ⟨t,ht,ht0,scalarAt183 d T D i σ η ρ t hp (poleMean183 d D i σ _ _) ?_⟩
  have hh := (div_lt_iff₀ hd).mp (hN t (hjN.trans ht.1))
  have hb := (le_div_iff₀ (pow_pos (zero_lt_one.trans hp) t)).mp htp
  change C < ρ^t * (-delta d (some i) + η) + poleSum183 d D i σ (ρ^t) ρ
  linarith only [hh,hb]

omit [IsGalois ℚ E] in
theorem equalArea224 (h : ∀ g : Gal(E/ℚ), area224 d D i g 1 = delta d (some i))
    {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∃ gap : ℕ,
      ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap),
        0 < t ∧ atBand d T D (some i) σ η (Real.exp δ) t :=
  scalar224 d T D i σ (fun g => by rw [h g]; exact sub_lt_self _ hη)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scalar224
#print axioms Erdos366.Skeleton.Neutral.equalArea224
