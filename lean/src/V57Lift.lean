import V57Cancel
namespace Erdos366.Phase
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

open MvPolynomial
variable {ι R F : Type} [CommRing R] [CommRing F] (τ : R →+* ℂ)
  (P : MvPolynomial ι R) (s : R →+* F) (κ : F →+* ℂ)
  (A : MvPolynomial (Option ι) F) (b : ℕ)

theorem map_phi : MvPolynomial.map s (phi P) = phi (MvPolynomial.map s P) := by
  rw [phi,phi,map_add,map_mul,map_sub,map_one,map_X,map_rename]

/-- Multiplying an entry with independently extended coefficients retains
the specialization, even when the extension field depends on b. -/
theorem lift_one :
    Polynomial.eval 1 (optionEquivLeft F ι (MvPolynomial.map s (phi P) ^ b * A)) =
      Polynomial.eval 1 (optionEquivLeft F ι A) := by
  rw [map_phi,phi_mul_one]

theorem lift_eval (hs : κ.comp s = τ) (z : ι → ℂ) (d : ℂ) :
    eval₂ κ (Option.elim' d z) (MvPolynomial.map s (phi P) ^ b * A) =
      value τ P z d ^ b * eval₂ κ (Option.elim' d z) A := by
  rw [eval₂_mul,eval₂_pow,eval₂_map,hs,value]

theorem lift_log (hs : κ.comp s = τ) (z : ι → ℂ) (d : ℂ) :
    Real.log ‖eval₂ κ (Option.elim' d z) (MvPolynomial.map s (phi P) ^ b)‖ =
      (b : ℝ) * Real.log ‖value τ P z d‖ := by
  rw [eval₂_pow,eval₂_map,hs,norm_pow,Real.log_pow,value]

end
end Erdos366.Phase
