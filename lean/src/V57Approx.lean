import V57ApproxRing
import Mathlib.Tactic.Abel

namespace Erdos366.Phase
noncomputable section
set_option autoImplicit false

variable {ι R : Type} [CommRing R] (D : Set (ι → ℂ)) (σ : R →+* ℂ)

variable (hd : DenseRange σ) [CompactSpace (↥D)]
variable {f : (ι → ℂ) → ℂ} {ε : ℝ}

/-- Read the closure as uniform approximation by polynomials over R. -/
theorem approx_raw (hf : Ap (polyRing D σ hd) (fun z : D => f z.val)) (hε : 0 < ε) :
    ∃ P : MvPolynomial ι R, ∀ x ∈ D, ‖MvPolynomial.eval₂ σ x P - f x‖ < ε := by
  obtain ⟨u,hu,he⟩ := hf
  change u ∈ closure ((evalOnDomain D σ).range : Set C(↥D,ℂ)) at hu
  obtain ⟨g,hg,h⟩ := Metric.mem_closure_iff.mp hu ε hε
  obtain ⟨P,rfl⟩ := RingHom.mem_range.mp hg
  refine ⟨P,fun x hx => ?_⟩
  have hdist := (ContinuousMap.dist_apply_le_dist (⟨x,hx⟩ : D)).trans_lt h
  rw [he,evalOnDomain_apply,dist_comm,dist_eq_norm] at hdist
  exact hdist

/-- The zero constant coefficient is exact over R. Centering a polynomial
at zero can at most double the uniform approximation error. -/
theorem approx_zero (h0 : (0 : ι → ℂ) ∈ D)
    (hf : Ap (polyRing D σ hd) (fun z : D => f z.val))
    (hf0 : f 0 = 0) (hε : 0 < ε) :
    ∃ P : MvPolynomial ι R, MvPolynomial.constantCoeff P = 0 ∧
      ∀ x ∈ D, ‖MvPolynomial.eval₂ σ x P - f x‖ < ε := by
  obtain ⟨P,hP⟩ := approx_raw D σ hd hf (half_pos hε)
  refine ⟨P - MvPolynomial.C (MvPolynomial.constantCoeff P),?_,fun x hx => ?_⟩
  · rw [map_sub,MvPolynomial.constantCoeff_C,sub_self]
  have hc := hP 0 h0
  rw [hf0,sub_zero,MvPolynomial.eval₂_zero_apply] at hc
  rw [← MvPolynomial.coe_eval₂Hom,map_sub,MvPolynomial.eval₂Hom_C,
    MvPolynomial.coe_eval₂Hom]
  rw [show MvPolynomial.eval₂ σ x P - σ (MvPolynomial.constantCoeff P) - f x =
      MvPolynomial.eval₂ σ x P - f x - σ (MvPolynomial.constantCoeff P) by abel]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add (hP x hx) hc).trans_eq (add_halves ε))

end
end Erdos366.Phase
