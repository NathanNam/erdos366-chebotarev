import SK186Padding

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.Skeleton.Depths Erdos366.BatchGate Erdos366.RingGate
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8400

variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

open Finset InnerProductSpace

omit [Fintype A] in
theorem conjArr186 (M : Matrix (Fin N) A (𝓞 E)) (s : A → ℝ) (σ : E →+* ℂ) (i j) :
    arr186 M s (star σ).toRatAlgHom i j = star (arr186 M s σ.toRatAlgHom i j) := by
  change star (σ (M i j : E)) * (s j : ℂ) = star (σ (M i j : E) * (s j : ℂ))
  rw [star_mul',Complex.star_def,Complex.conj_ofReal]

omit [Fintype A] in
theorem arrMul186 (M : Matrix (Fin N) A (𝓞 E)) (s : A → ℝ)
    (R : Matrix (Fin N) (Fin N) (𝓞 E)) (σ : E →ₐ[ℚ] ℂ) (i : Fin N) (j : A) :
    arr186 (R*M) s σ i j = ∑ k, σ (R i k : E) * arr186 M s σ k j := by
  let ρ := σ.toRingHom.comp (algebraMap (𝓞 E) E)
  change ρ ((R*M) i j) * (s j : ℂ) = ∑ k, ρ (R i k) * (ρ (M k j) * (s j : ℂ))
  rw [Matrix.mul_apply,map_sum,Finset.sum_mul]
  exact sum_congr rfl fun k _ => by rw [map_mul,mul_assoc]

/-- Coordinate identity on the original letters. -/
theorem errorAt186 (M : Matrix (Fin N) A (𝓞 E)) (s : A → ℝ)
    (R : Matrix (Fin N) (Fin N) (𝓞 E)) (σ : E →ₐ[ℚ] ℂ)
    (q : Fin N → ℕ) (i : Fin N) (c : Fin N → ℂ)
    (hc : (∑ j, c j • arr186 M s σ j) = gramSchmidt ℂ (arr186 M s σ) i) (a : A) :
    arr186 (R*M) s σ i a - (q i : ℂ) * gramSchmidt ℂ (arr186 M s σ) i a =
      ∑ j, (σ (R i j : E) - (q i : ℂ) * c j) * arr186 M s σ j a := by
  rw [arrMul186,← hc,coord186,Finset.mul_sum]
  simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc]

theorem roundError186 (M : Matrix (Fin N) A (𝓞 E)) (s : A → ℝ)
    (R : Matrix (Fin N) (Fin N) (𝓞 E)) (U : Matrix (Fin N) B (𝓞 E))
    (σ : E →ₐ[ℚ] ℂ) (q : Fin N → ℕ) (i : Fin N) (c : Fin N → ℂ)
    (hc : (∑ j, c j • arr186 M s σ j) = gramSchmidt ℂ (arr186 M s σ) i)
    {H : ℝ} (hh : 1 ≤ H) (hn : (N:ℝ) ≤ H) (hm : (Fintype.card (A ⊕ B):ℝ) ≤ H)
    (hU : boundedEntries U H) (hr : ∀ j, ‖arr186 M s σ j‖ ≤ H)
    (hR : ∀ j, ‖σ (R i j : E) - (q i : ℂ) * c j‖ ≤ H) :
    ‖arr186 (appendCols (R*M) U) (Sum.elim s (fun _ => 1)) σ i -
      idealRow186 B (arr186 M s σ) q i‖ ≤ H^4 := by
  have h₀ := zero_le_one.trans hh
  refine (space186 _ (pow_nonneg h₀ 3) ?_).trans ?_
  · rintro (a|b)
    · change ‖arr186 (R*M) s σ i a - (q i : ℂ) * gramSchmidt ℂ (arr186 M s σ) i a‖ ≤ _
      rw [errorAt186 M s R σ q i c hc]
      apply (norm_sum_le _ _).trans
      have hb (j) : ‖(σ (R i j : E) - (q i : ℂ) * c j) * arr186 M s σ j a‖ ≤ H * H := by
        rw [norm_mul]
        exact mul_le_mul (hR j) ((PiLp.norm_apply_le _ a).trans (hr j)) (norm_nonneg _) h₀
      apply (sum_le_sum (fun j _ => hb j)).trans
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,show H^3 = H*(H*H) by ring]
      exact mul_le_mul_of_nonneg_right hn (mul_nonneg h₀ h₀)
    · change ‖σ (U i b : E) * ((1:ℝ) : ℂ) - (q i : ℂ) * 0‖ ≤ _
      rw [Complex.ofReal_one,mul_one,mul_zero,sub_zero]
      exact (hU i b σ).trans (by
        simpa only [pow_one] using pow_le_pow_right₀ hh (show 1 ≤ (3:ℕ) by decide))
  · rw [show H^4 = H * H^3 by ring]
    exact mul_le_mul_of_nonneg_right hm (pow_nonneg h₀ _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.conjArr186
#print axioms Erdos366.Skeleton.Neutral.arrMul186
#print axioms Erdos366.Skeleton.Neutral.errorAt186
#print axioms Erdos366.Skeleton.Neutral.roundError186
