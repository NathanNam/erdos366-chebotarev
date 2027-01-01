import R18Real

namespace Erdos366.Split
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MeasureTheory
variable {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] {k : ℕ}

/-- A measurable choice among finitely many continuous local functions
remains integrable on a bounded positive band with any inverse power. -/
theorem band_integrable (l h : ℝ) (hl : 0 < l) (f : ℝ → J) (hf : Measurable f)
    (A : J → ℝ → ℝ) (hA : ∀ j, Continuous (A j)) (d : ℕ) :
    IntegrableOn (fun u => A (f u) u / u^d) (Set.Ico l h) := by
  classical
  let g := fun j => (f ⁻¹' {j}).indicator (fun u => A j u / u^d)
  have eq : (fun u => A (f u) u / u^d) = (fun u => ∑ j, g j u) := by
    funext u
    rw [Finset.sum_eq_single (f u)]
    · exact (Set.indicator_of_mem (show u ∈ f ⁻¹' {f u} by simp) (fun x => A (f u) x / x^d)).symm
    · intro j _ hj
      exact Set.indicator_of_notMem (show u ∉ f ⁻¹' {j} from Ne.symm hj) _
    · simp
  rw [eq]
  refine integrable_finsetSum _ fun j _ => ?_
  have cont : ContinuousOn (fun u => A j u / u^d) (Set.Icc l h) :=
    (hA j).continuousOn.div (continuous_id.pow d).continuousOn
      (fun _ hu => pow_ne_zero d (hl.trans_le hu.1).ne')
  exact Integrable.indicator (cont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
    (hf (measurableSet_singleton j))

theorem band_all (l h : ℝ) (hl : 0 < l) (f : ℝ → J) (hf : Measurable f)
    (A : J → ℝ → ℝ) (D : J → ℕ → ℝ → ℝ) (B : J → ℕ → ℝ)
    (hA : ∀ j, Continuous (A j)) (hD : ∀ j i, Continuous (D j i)) :
    IntegrableOn (fun u => A (f u) u / u^2) (Set.Ico l h) ∧
    (∀ i, IntegrableOn (fun u => D (f u) i u / u^2) (Set.Ico l h)) ∧
    (∀ i, IntegrableOn (fun u => B (f u) i / u) (Set.Ico l h)) := by
  refine ⟨band_integrable l h hl f hf A hA 2,
    fun i => band_integrable l h hl f hf (fun j => D j i) (fun j => hD j i) 2,?_⟩
  intro i
  simpa only [pow_one] using band_integrable l h hl f hf (fun j _ => B j i)
    (fun _ => continuous_const) 1

/-- Integrate the pointwise block formula on a measurable finite family.
One factor of the frequency cancels in the common-shift term. -/
theorem band (l h : ℝ) (hl : 0 < l) (f : ℝ → J) (hf : Measurable f)
    (A : J → ℝ → ℝ) (D : J → ℕ → ℝ → ℝ) (B : J → ℕ → ℝ) (t : ℕ → ℝ)
    (hA : ∀ j, Continuous (A j)) (hD : ∀ j i, Continuous (D j i))
    (eq : ∀ j u, l ≤ u → A j u = ∑ i ∈ Finset.range k, (D j i u + u * t i * B j i)) :
    (∫ u in Set.Ico l h, A (f u) u / u^2) = ∑ i ∈ Finset.range k,
      ((∫ u in Set.Ico l h, D (f u) i u / u^2) + t i * (∫ u in Set.Ico l h, B (f u) i / u)) := by
  obtain ⟨_,hdi,hbi⟩ := band_all l h hl f hf A D B hA hD
  let g := fun i u => D (f u) i u / u^2 + t i * (B (f u) i / u)
  have hg (i) : IntegrableOn (g i) (Set.Ico l h) :=
    (hdi i).add (Integrable.const_mul (hbi i) (t i))
  trans ∫ u in Set.Ico l h, ∑ i ∈ Finset.range k, g i u
  · apply setIntegral_congr_fun measurableSet_Ico
    intro u hu
    change A (f u) u / u^2 = ∑ i ∈ Finset.range k, g i u
    rw [eq _ _ hu.1, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne := (hl.trans_le hu.1).ne'
    unfold g
    field_simp
  · rw [integral_finsetSum _ (fun i _ => hg i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold g
    rw [integral_add (hdi i) (Integrable.const_mul (hbi i) (t i)), integral_const_mul]

end
end Erdos366.Split
