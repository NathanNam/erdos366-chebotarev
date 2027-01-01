import OrthoRepair

/-! Approximate just the real factor. A single sequence of algebraic
companions works at all embeddings, including after any automorphism. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open scoped ComplexConjugate
open Global366.Mark24
variable {ζ u : K}

theorem mapped_repair (ζ u t : K) (σ : K →ₐ[ℚ] ℂ) :
    gramPair (σ (firstC ζ u t)) (σ (secondC ζ u t)) (σ (1-u)) (σ (ζ-ζ^2*u)) =
      repaired (σ ζ) (σ u) (σ t) := by
  simp only [repaired,firstC,secondC,factor,map_div₀,map_add,map_sub,map_one,map_ofNat,map_pow,map_mul]

theorem ratio_approx (hu : u ≠ 0) :
    ∃ t : ℕ → K, (∀ l, t l ≠ 0) ∧
      ∀ τ : K →ₐ[ℚ] ℂ, Tendsto (fun l => τ (t l)) atTop (𝓝 (ratio ‖τ u‖ : ℂ)) := by
  let p : InfinitePlace K → Unit → ℝ := fun v _ => -Real.log (ratio (v u))
  obtain ⟨s,hs,ht⟩ := SymBlock.place_scales p
  refine ⟨fun l => s l (),fun l => hs l (),fun τ => ?_⟩
  have hp : 0 < ratio ‖τ u‖ := by
    have he : 0 < ‖τ u‖ := norm_pos_iff.mpr ((map_ne_zero_iff τ τ.injective).mpr hu)
    unfold ratio
    positivity
  have h := ht τ ()
  change Tendsto _ _ (𝓝 (Real.exp (- -Real.log (ratio ‖τ u‖)) : ℂ)) at h
  rw [neg_neg,Real.exp_log hp] at h
  exact h

theorem continuous_repaired (ζ u : ℂ) : Continuous (repaired ζ u) := by
  unfold repaired gramPair firstC secondC hexA hexB
  fun_prop

theorem all_places (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) :
    ∃ t : ℕ → K, (∀ l, (1-u)*secondC ζ u (t l) - (ζ-ζ^2*u)*firstC ζ u (t l) = 1) ∧
      ∀ τ : K →ₐ[ℚ] ℂ, Tendsto (fun l =>
        gramPair (τ (firstC ζ u (t l))) (τ (secondC ζ u (t l)))
          (τ (1-u)) (τ (ζ-ζ^2*u))) atTop (𝓝 0) := by
  obtain ⟨t,_,ht⟩ := ratio_approx hu
  refine ⟨t,fun l => fixed_det hz u (t l),fun τ => ?_⟩
  have hζ : (τ ζ)^2+τ ζ+1=0 := by
    simpa only [map_add,map_pow,map_one,map_zero] using congrArg τ hz
  have hh := (continuous_repaired (τ ζ) (τ u)).continuousAt.tendsto.comp (ht τ)
  rw [repair_zero hζ ((map_ne_zero_iff τ τ.injective).mpr hu)] at hh
  simp only [mapped_repair]
  exact hh

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms ratio_approx
#print axioms all_places
