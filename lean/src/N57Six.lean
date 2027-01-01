import N57Match
namespace Erdos366.Noise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {α : Type} [Fintype α] {v : α → ℂ} {δ : ℝ}
variable [Nonempty α] {f g : ℂ → ℂ}

/-- The six functions are constant, identity, conjugate, square,
conjugate square and squared modulus. -/
theorem matches_product (hv : Moments v δ) (hf : Aff f) (hg : Aff g) :
    Matches v δ (fun z => f z * g z) := by
  obtain ⟨a,b,c,ha⟩ := hf
  obtain ⟨d,e,k,hd⟩ := hg
  have he : (fun z => f z * g z) =
      fun z => a*d + (a*e+b*d)*z + (a*k+c*d)*star z + b*e*(z*z) +
        c*k*star (z*z) + (b*k+c*e)*(z*star z) := by
    funext z
    simp only [ha,hd,star_mul]
    ring
  rw [he]
  exact matches_add (matches_add (matches_add (matches_add
    (matches_add (matches_const _) (matches_scale _ (matches_first hv)))
    (matches_scale _ (matches_star (matches_first hv))))
    (matches_scale _ (matches_second hv)))
    (matches_scale _ (matches_star (matches_second hv))))
    (matches_scale _ (matches_modulus hv))

theorem six_moments (hv : Moments v δ) (hf : Quad f) : Matches v δ f := by
  induction hf with
  | prod a b => exact matches_product hv a b
  | add _ _ ih ig => exact matches_add ih ig
  | scale c _ ih => exact matches_scale c ih
  | conj _ ih => exact matches_star ih

end
end Erdos366.Noise
