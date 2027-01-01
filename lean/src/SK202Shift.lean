import SK184Cold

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


open WindowPrice Erdos366.Skeleton.ShortRows

/-- Upper and lower endpoints of the signed height shift. This
argument does not assume the log budget or the target is positive. -/
theorem endpoints202 {κ ρ s η Δ A : ℝ} (hκ : 0 < κ) (hρ : 1 < ρ) (hs : 0 < s)
    (hη : 0 < η) (hδ : -Δ/ρ < -Δ+η) (hA : A ≤ η*s) :
    max (κ * (s * (-Δ + η) + A) / (κ*s))
        (κ * (s * (-Δ + η) + A) / (κ*(ρ*s))) ≤ -Δ + 3*η := by
  rw [mul_div_mul_left _ _ hκ.ne',mul_div_mul_left _ _ hκ.ne']
  refine max_le ((div_le_iff₀ hs).mpr ?_) ((div_le_iff₀ (by positivity : 0 < ρ*s)).mpr ?_)
  · linarith only [hA,mul_pos hη hs]
  have hc := mul_lt_mul_of_pos_right ((div_lt_iff₀ (zero_lt_one.trans hρ)).mp hδ) hs
  have hp := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hρ hη) hs
  linarith only [hA,hc,hp]

omit [IsGalois ℚ E] in
/-- Select one width for all blocks before choosing a prime, a
band count or any actual row. -/
theorem width202 {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ ∈ Set.Ioo 0 r, ∀ h : Option S,
      -delta d h / Real.exp δ < -delta d h + η := by
  have he (h : Option S) : ∀ᶠ δ : ℝ in 𝓝 0, -delta d h / Real.exp δ < -delta d h + η := by
    have hc : Continuous (fun δ => -delta d h / Real.exp δ) :=
      continuous_const.div Real.continuous_exp (fun _ => (Real.exp_pos _).ne')
    exact (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using hη))
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr he)
  refine ⟨r,hr,fun δ hδ => h ?_⟩
  simpa only [Real.dist_eq,sub_zero,abs_of_pos hδ.1] using hδ.2

theorem far202 {η : ℝ} (hη : 0 < η) (A : ℝ) :
    ∃ B : ℝ, ∀ h : Option S, ∀ u : ℝ, B ≤ u →
      A + Real.log (Fintype.card (Idx n h) : ℝ) ≤ η * Real.exp u := by
  have ht := Real.tendsto_exp_atTop.const_mul_atTop hη
  have he (h : Option S) := ht.eventually
    (eventually_ge_atTop (A + Real.log (Fintype.card (Idx n h) : ℝ)))
  obtain ⟨B,hB⟩ := eventually_atTop.mp (eventually_all.mpr he)
  exact ⟨B,fun h u hu => hB u hu h⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.endpoints202
#print axioms Erdos366.Skeleton.Neutral.width202
#print axioms Erdos366.Skeleton.Neutral.far202
