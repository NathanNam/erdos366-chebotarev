import CrossEnd
import OAI.NumberTheory.Beal.Calibration.LatticeApproximation

/-! At any mark with nonzero second coordinate the first auxiliary row can be
sheared to make the Gram overlap arbitrarily small at every embedding.
The shear targets commute with conjugation even at real embeddings. -/
namespace Global366.SlotEnergy.Component.Splice.Cross
open GainLink.Packet GainLink NumberField Filter SymStep Ortho Global366.Mark24
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

private theorem self_ne (x y : ℂ) (hy : y ≠ 0) : gramPair x y x y ≠ 0 := by
  have hb : hexB y ≠ 0 :=
    div_ne_zero hy (by exact_mod_cast hexScale_pos.ne')
  have hp : 0 < ‖hexB y‖ := norm_pos_iff.mpr hb
  unfold gramPair
  rw [Complex.conj_mul',Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_add,Complex.ofReal_ne_zero]
  positivity

private def shear (x y : ℂ) :=
  conj (-(gramPair (-y⁻¹) 0 x y) / gramPair x y x y)

private theorem shear_conj (x y : ℂ) : shear (conj x) (conj y) = conj (shear x y) := by
  simp only [shear,gramPair,hexA,hexB,map_add,map_mul,map_div₀,map_neg,map_inv₀,
    map_zero,map_ofNat,Complex.conj_ofReal,starRingEnd_self_apply]

private theorem shear_exact (x y : ℂ) (hy : y ≠ 0) :
    gramPair (-y⁻¹+shear x y*x) (0+shear x y*y) x y = 0 := by
  rw [gram_add,shear,starRingEnd_self_apply,div_mul_cancel₀ _ (self_ne x y hy),add_neg_cancel]

variable {K : Type} [Field K] [NumberField K] {x y : K}

private theorem all_shears (x y : K) (hy : y ≠ 0) :
    ∃ t : ℕ → K, ∀ τ : K →ₐ[ℚ] ℂ, Tendsto (fun l =>
      gramPair (τ (-y⁻¹+t l*x)) (τ (0+t l*y)) (τ x) (τ y)) atTop (𝓝 0) := by
  obtain ⟨u,hu⟩ := OAI.NumberTheory.Beal.ArchApprox.approximate
    (fun σ : K →+* ℂ => shear (σ x) (σ y)) (fun σ => shear_conj (σ x) (σ y))
  let t : ℕ → K := fun l => (l:K)⁻¹ * (u l : K)
  refine ⟨t,fun τ => ?_⟩
  have ht : Tendsto (fun l => τ (t l)) atTop (𝓝 (shear (τ x) (τ y))) := by
    simp only [t,map_mul,map_inv₀,map_natCast]
    exact hu τ.toRingHom
  have hc : Continuous (fun z : ℂ =>
      gramPair (-(τ y)⁻¹+z*τ x) (0+z*τ y) (τ x) (τ y)) := by
    unfold gramPair hexA hexB
    fun_prop
  have h := hc.continuousAt.tendsto.comp ht
  simpa only [Function.comp_def,map_add,map_neg,map_inv₀,map_mul,map_zero,
    shear_exact (τ x) (τ y) ((map_ne_zero_iff τ τ.injective).mpr hy)] using h

theorem small_general (hy : y ≠ 0) (n : ℕ) :
    ∃ c d : K, x*d-y*c=1 ∧
      ∀ (τ : K →ₐ[ℚ] ℂ) (g : Aut K) (i : Fin (n+1)),
        G n i.val (overlapAt x y c d τ g) < 2 := by
  obtain ⟨t,ht⟩ := all_shears x y hy
  have hs : ∀ᶠ l in atTop, ∀ (τ : K →ₐ[ℚ] ℂ) (g : Aut K) (i : Fin (n+1)),
      G n i.val (overlapAt x y (-y⁻¹+t l*x) (0+t l*y) τ g) < 2 := by
    refine Filter.eventually_all.mpr fun τ => Filter.eventually_all.mpr fun g =>
      Filter.eventually_all.mpr fun i => ?_
    have h : Tendsto (fun l => overlapAt x y (-y⁻¹+t l*x) (0+t l*y) τ g)
        atTop (𝓝 0) := by
      have k := (ht (τ.comp g.symm.toAlgHom)).norm.pow 2
      rw [norm_zero,zero_pow (by decide : 2 ≠ 0)] at k
      exact k
    have h' := (continuous_G n i.val).continuousAt.tendsto.comp h
    rw [G_zero] at h'
    exact h'.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))
  obtain ⟨l,hl⟩ := hs.exists
  refine ⟨_,_,?_,hl⟩
  linear_combination mul_inv_cancel₀ hy

end
end Global366.SlotEnergy.Component.Splice.Cross
#print axioms Global366.SlotEnergy.Component.Splice.Cross.small_general
