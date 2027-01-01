import J57Base
namespace Erdos366.Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {F S : Type} [Field F] [Field S]

/-- For the chosen embedding, one automorphism of the base field
realizes complex conjugation. Total imaginarity is unnecessary here. -/
theorem conj_exists [NumberField F] (σ : F →+* ℂ) [IsGalois ℚ F] :
    ∃ c : F ≃+* F, ∀ y, σ (c y) = star (σ y) := by
  obtain ⟨c,hc⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    σ (NumberField.ComplexEmbedding.conjugate σ) (RingHom.ext_rat _ _)
  exact ⟨c.symm.toRingEquiv,fun y => RingHom.congr_fun hc y⟩

theorem noise_norm (f : S →+* ℂ) {x : S} {k : ℕ} (hk : 0 < k) (hx : x ^ k = 1) :
    ‖f x‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,hx,map_one]) hk.ne'

theorem noisy_unit {σ : F →+* ℂ} {c : F ≃+* F} (hc : ∀ y, σ (c y) = star (σ y))
    (s : F →+* S) (f : S →+* ℂ) (hf : f.comp s = σ) (y : F) {x : S} (hx : ‖f x‖ = 1) :
    f (s (c y) + x⁻¹) = star (f (s y + x)) ∧ ‖f (s y + x)‖ ≤ ‖σ y‖ + 1 := by
  have he (z : F) : f (s z) = σ z := RingHom.congr_fun hf z
  rw [map_add,map_add,map_inv₀,he,he,hc,star_add,Complex.inv_eq_conj hx]
  exact ⟨rfl,(norm_add_le _ _).trans_eq (by rw [hx])⟩

theorem noisy_input {σ : F →+* ℂ} {c : F ≃+* F} (hc : ∀ y, σ (c y) = star (σ y))
    (s : F →+* S) (f : S →+* ℂ) (hf : f.comp s = σ) (y : F)
    {x : S} {k : ℕ} (hk : 0 < k) (hx : x ^ k = 1) :
    f (s (c y) + x⁻¹) = star (f (s y + x)) ∧ ‖f (s y + x)‖ ≤ ‖σ y‖ + 1 :=
  noisy_unit hc s f hf y (noise_norm f hk hx)

/-- Spectral 4411–4413. The base automorphism precedes the choice of
extension field, embedding, signal, noise element and root order. -/
theorem conj_for_extensions [NumberField F] (σ : F →+* ℂ) [IsGalois ℚ F] :
    ∃ c : F ≃+* F, (∀ y, σ (c y) = star (σ y)) ∧
      ∀ {K : Type} [Field K] (s : F →+* K) (f : K →+* ℂ), f.comp s = σ →
      ∀ (y : F) (x : K) {k : ℕ}, 0 < k → x ^ k = 1 →
        f (s (c y) + x⁻¹) = star (f (s y + x)) ∧ ‖f (s y + x)‖ ≤ ‖σ y‖ + 1 := by
  obtain ⟨c,hc⟩ := conj_exists σ
  refine ⟨c,hc,?_⟩
  intro K _ s f hf y x k hk hx
  exact noisy_input hc s f hf y hk hx

end
end Erdos366.Chain
