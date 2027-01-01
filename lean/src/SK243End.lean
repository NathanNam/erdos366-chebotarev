import SK243Weighted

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

theorem average243 {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hm : ∀ φ, M ≤ orbit243 d D i σ φ (Real.exp δ)) :
    let ρ := Real.exp δ
    let C := Real.log (D.z D.N)-Real.log (D.z 0)+1
    ∀ᶠ L : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
      M*((L:ℝ)*δ-C) ≤ δ * ∑ k ∈ Finset.range L,
        poleSum183 d D i σ (ρ^(j+k)) ρ / ρ^(j+k) := by
  intro ρ C
  have hr : 1 < ρ := Real.one_lt_exp_iff.mpr hδ
  have hc : 0 ≤ 1-1/ρ := sub_nonneg.mpr (div_le_self one_pos.le hr.le)
  have hd : 1-1/ρ ≤ δ := by
    have ht := Real.add_one_le_exp (-δ)
    rw [Real.exp_neg,← one_div] at ht
    change 1-1/Real.exp δ ≤ δ
    linarith only [ht]
  filter_upwards [window224 D hr] with L hL
  filter_upwards [hL,good243 (E := E) D hr] with j hj hf
  obtain ⟨Q,hQ,h⟩ := hj
  have he : Real.log ρ = δ := Real.log_exp _
  rw [he] at h
  apply le_trans (mul_le_mul_of_nonneg_left h hM)
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum fun p hp =>
    perPrime243 d D i σ hr hm j L p (hQ p hp).1 (hQ p hp).2 (hf p (hQ p hp).1))
  rw [← Finset.mul_sum,Finset.sum_comm]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
    subset224 d D i σ Q (s := ρ^(j+k)) (ρ := ρ) (pow_pos (Real.exp_pos _) _)) hc).trans
    (mul_le_mul_of_nonneg_right hd (Finset.sum_nonneg fun k _ =>
      div_nonneg (poleNonneg224 d D i σ _ _) (pow_pos (Real.exp_pos _) _).le))

/-- It suffices that the averaged area for each conjugacy class
exceeds the demanded rate. No hypothesis on the individual
areas within one orbit of labels is needed. -/
theorem scalar243 {η : ℝ}
    (h : ∀ g : Gal(E/ℚ), delta d (some i) - η < orbit243 d D i σ g 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∃ gap : ℕ,
      ∀ᶠ j : ℕ in atTop, ∃ t ∈ Set.Icc j (j+gap),
        0 < t ∧ atBand d T D (some i) σ η (Real.exp δ) t := by
  by_cases hs : delta d (some i) ≤ η
  · exact unitRows183 d T D i σ hs
  obtain ⟨g,_,hg⟩ := Finset.exists_min_image Finset.univ
    (fun g => orbit243 d D i σ g 1) Finset.univ_nonempty
  obtain ⟨M,hM,hg'⟩ := exists_between (h g)
  obtain ⟨r,hr,hr'⟩ := exists_between hM
  have hm : 0 < M := (sub_pos.mpr (lt_of_not_ge hs)).trans hM
  obtain ⟨a,ha,hA⟩ := areas243 d D i σ
    (show ∀ u, M < orbit243 d D i σ u 1 from fun u => hg'.trans_le (hg u (Finset.mem_univ u)))
  refine ⟨a,ha,fun δ hδ => ?_⟩
  let ρ := Real.exp δ
  have hp : 1 < ρ := Real.one_lt_exp_iff.mpr hδ.1
  obtain ⟨gap,hgaps⟩ := pigeon224 hδ.1 hr'
    (fun t => poleSum183 d D i σ (ρ^t) ρ / ρ^t)
    (average243 d D i σ hδ.1 hm.le (hA δ hδ))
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


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.average243
#print axioms Erdos366.Skeleton.Neutral.scalar243
