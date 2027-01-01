import SK276Runs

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


/-- One colour works for arbitrarily small pairs of positive tolerances. -/
theorem freeze277 {ι : Type} [Fintype ι] [Nonempty ι] (A : ι → ℝ → ℝ → Prop)
    (h : ∀ b : ℝ, 0 < b → ∃ i θ δ, θ ∈ Set.Ioo 0 b ∧ δ ∈ Set.Ioo 0 b ∧ A i θ δ) :
    ∃ i, ∀ b : ℝ, 0 < b → ∃ θ δ, θ ∈ Set.Ioo 0 b ∧ δ ∈ Set.Ioo 0 b ∧ A i θ δ := by
  by_contra! hn
  choose b hb hbad using hn
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image b Finset.univ_nonempty
  obtain ⟨i,θ,δ,hθ,hδ,ha⟩ := h (b j) (hb j)
  have hle := hj i (Finset.mem_univ i)
  exact hbad i θ δ ⟨hθ.1,hθ.2.trans_le hle⟩ ⟨hδ.1,hδ.2.trans_le hle⟩ ha

/-- A single margin is large enough for all finitely many archimedean
changes when a smaller interval is nested in the first one. -/
theorem margin277 {ι : Type} [Fintype ι] (a : ι → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∀ θ δ : ℝ, θ ∈ Set.Ioo 0 b → δ ∈ Set.Ioo 0 b →
      ∀ i, θ + (Real.exp δ - 1) * |a i| ≤ η := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, t + (Real.exp t - 1) * |a i| < η := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun t : ℝ => t + (Real.exp t - 1) * |a i|) := by fun_prop
    exact (hc.continuousAt (x := 0)).eventually (gt_mem_nhds (by simpa using hη))
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨b,hb,fun θ δ hθ hδ i => ?_⟩
  have hh := hb' (y := max θ δ) (by
    rw [Real.dist_eq,sub_zero,abs_of_pos (lt_max_of_lt_left hθ.1)]
    exact max_lt hθ.2 hδ.2) i
  exact le_trans (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (Real.exp_le_exp.mpr (le_max_right _ _)) _) (abs_nonneg _))) hh.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.freeze277
#print axioms Erdos366.Skeleton.Neutral.margin277
