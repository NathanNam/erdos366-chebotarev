import OrthoPlaces

/-! The same sequence recovers both unit values of the mixing polynomial
for all conjugate labels, at every fixed degree and index. -/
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

def defect (ζ u t : K) (τ : K →ₐ[ℚ] ℂ) (g : Aut K) : ℝ :=
  ‖gramPair (τ (g.symm (firstC ζ u t))) (τ (g.symm (secondC ζ u t)))
    (τ (g.symm (1-u))) (τ (g.symm (ζ-ζ^2*u)))‖^2

theorem continuous_G (n i : ℕ) : Continuous (G n i) := by
  unfold G
  fun_prop

theorem labels (hz : ζ^2+ζ+1=0) (hu : u ≠ 0) :
    ∃ t : ℕ → K, (∀ l, (1-u)*secondC ζ u (t l) - (ζ-ζ^2*u)*firstC ζ u (t l) = 1) ∧
      ∀ (τ : K →ₐ[ℚ] ℂ) (g : Aut K) (n i : ℕ),
        Tendsto (fun l => G n i (defect ζ u (t l) τ g)) atTop (𝓝 1) := by
  obtain ⟨t,hd,ht⟩ := all_places hz hu
  refine ⟨t,hd,fun τ g n i => ?_⟩
  have h : Tendsto (fun l => defect ζ u (t l) τ g) atTop (𝓝 0) := by
    have k := (ht (τ.comp g.symm.toAlgHom)).norm.pow 2
    rw [norm_zero,zero_pow (by decide : 2 ≠ 0)] at k
    exact k
  rw [← G_zero n i]
  exact (continuous_G n i).continuousAt.tendsto.comp h

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms continuous_G
#print axioms labels
