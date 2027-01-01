import SK186Padding
import SK186Perturb
import SK186Budget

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

open InnerProductSpace

/-- One embedding. The known error is absolute, so first divide it by
the applicable lower bound on each scaled residual. Then reverse the
order for the perturbed rows while retaining the original order for r. -/
theorem gammaPoint186 (r : Fin N → EuclideanSpace ℂ A)
    (w : Fin N → EuclideanSpace ℂ (A ⊕ B)) (q : Fin N → ℕ)
    {H Q δ : ℝ} (hh : 1 ≤ H) (hd : 0 ≤ δ) (hn : (N:ℝ) * δ < 1)
    (hQ : H^5 ≤ Q * δ) (hp : ∀ i, 0 < q i) (hq : ∀ i, Q ≤ (q i:ℝ))
    (hlo : ∀ i, 1 ≤ H * ‖gramSchmidt ℂ r i‖)
    (he : ∀ i, ‖w i - idealRow186 B r q i‖ ≤ H^4) (i : Fin N) :
    |Real.log (Metric.infDist (w i) (Submodule.span ℂ {z | ∃ j, i < j ∧ z = w j} :
      Set (EuclideanSpace ℂ (A ⊕ B)))) -
      (Real.log (Metric.infDist (r i) (Submodule.span ℂ {z | ∃ j, j < i ∧ z = r j} :
        Set (EuclideanSpace ℂ A))) + Real.log (q i))| ≤ drift186 N δ := by
  have hq' (j : Fin N) : 0 < (q j:ℝ) := by exact_mod_cast hp j
  have hr (j : Fin N) : 0 < ‖gramSchmidt ℂ r j‖ :=
    pos_of_mul_pos_right (zero_lt_one.trans_le (hlo j)) (zero_le_one.trans hh)
  have hu (j : Fin N) : 0 < ‖idealRow186 B r q j‖ := by
    rw [idealNorm186]
    exact mul_pos (hq' j) (hr j)
  have hw (j : Fin N) : ‖w j - idealRow186 B r q j‖ ≤ δ * ‖idealRow186 B r q j‖ := by
    rw [idealNorm186]
    exact rel186 hh hd hQ (hq j) (hr j).le (hlo j) (he j)
  have hg := perturb186 (idealRow186 B r q) w (idealOrth186 r q) hu hd hw i
  have hl := logEnvelope186 hd hn (hu i) hg
  rw [idealNorm186,mul_comm (q i:ℝ),Real.log_mul (hr i).ne' (hq' i).ne'] at hl
  rw [logResidual]
  exact hl

/-- A per-embedding error contributes once for each embedding;
the sum defining gamma has no degree normalization. -/
theorem sumDrift186 (f g : (E →ₐ[ℚ] ℂ) → ℝ) (a ε : ℝ)
    (h : ∀ σ, |f σ - (g σ + a)| ≤ ε) :
    |(∑ σ, f σ) - ((∑ σ, g σ) + (Module.finrank ℚ E : ℝ) * a)| ≤
      (Module.finrank ℚ E : ℝ) * ε := by
  have hc (z : ℝ) : (∑ _σ : E →ₐ[ℚ] ℂ, z) = (Module.finrank ℚ E : ℝ) * z := by
    rw [Finset.sum_const,Finset.card_univ,AlgHom.card,nsmul_eq_mul]
  rw [← hc a,← hc ε,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => h σ)

/-- Reverse-row error for the actual appended matrix, including all
auxiliary columns and the contribution of every embedding. -/
theorem gamma186 (M : Matrix (Fin N) A (𝓞 E)) (s : A → ℝ)
    (R : Matrix (Fin N) (Fin N) (𝓞 E)) (U : Matrix (Fin N) B (𝓞 E))
    (q : Fin N → ℕ) {H Q δ : ℝ} (hh : 1 ≤ H) (hd : 0 ≤ δ)
    (hn : (N:ℝ) * δ < 1) (hQ : H^5 ≤ Q * δ)
    (hp : ∀ i, 0 < q i) (hq : ∀ i, Q ≤ (q i:ℝ))
    (hlo : ∀ σ i, 1 ≤ H * ‖gramSchmidt ℂ (arr186 M s σ) i‖)
    (he : ∀ σ i, ‖arr186 (appendCols (R*M) U) (Sum.elim s (fun _ => 1)) σ i -
      idealRow186 B (arr186 M s σ) q i‖ ≤ H^4) (i : Fin N) :
    |gamma (appendCols (R*M) U) (Sum.elim s (fun _ => 1)) (fun j k => k < j) i -
      (gamma M s (· < ·) i + (Module.finrank ℚ E : ℝ) * Real.log (q i))| ≤
      (Module.finrank ℚ E : ℝ) * drift186 N δ := by
  unfold gamma
  refine sumDrift186 _ _ _ _ fun σ => ?_
  exact gammaPoint186 (arr186 M s σ)
    (arr186 (appendCols (R*M) U) (Sum.elim s (fun _ => 1)) σ)
    q hh hd hn hQ hp hq (hlo σ) (he σ) i

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.gammaPoint186
#print axioms Erdos366.Skeleton.Neutral.sumDrift186
#print axioms Erdos366.Skeleton.Neutral.gamma186
