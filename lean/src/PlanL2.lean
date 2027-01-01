import PlanL2Test

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open MeasureTheory FourierTransform SchwartzMap
open scoped ComplexConjugate ComplexInnerProductSpace ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {f g : ℝ → ℂ}

/-- The classical transform inherits square-integrability. -/
theorem fourier_memLp_pair (hf : Integrable f) (hf₂ : MemLp f 2 volume) :
    MemLp (𝓕 f) 2 volume :=
  (Lp.memLp _).ae_eq (fourier_pair_ae hf hf₂)

/-- Plancherel for the ordinary Fourier integrals, including integrability of the pairing. -/
theorem plancherel_pair (hf : Integrable f) (hf₂ : MemLp f 2 volume)
    (hg : Integrable g) (hg₂ : MemLp g 2 volume) :
    Integrable (fun x => conj (𝓕 f x) * 𝓕 g x) ∧
    (∫ x, conj (f x) * g x) = ∫ x, conj (𝓕 f x) * 𝓕 g x := by
  have he : (fun x => ⟪𝓕 (hf₂.toLp f) x, 𝓕 (hg₂.toLp g) x⟫) =ᵐ[volume]
      (fun x => conj (𝓕 f x) * 𝓕 g x) := by
    filter_upwards [fourier_pair_ae hf hf₂, fourier_pair_ae hg hg₂] with x hx hy
    rw [hx, hy, RCLike.inner_apply']
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) (𝓕 (hf₂.toLp f)) (𝓕 (hg₂.toLp g))).congr he, ?_⟩
  rw [← integral_congr_ae he, ← L2.inner_def, Lp.inner_fourier_eq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with x hx hy
  rw [hx, hy, RCLike.inner_apply']

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Corr
#print axioms fourier_memLp_pair
#print axioms plancherel_pair
