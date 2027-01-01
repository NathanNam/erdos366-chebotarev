import CP11Return

namespace Erdos366.ReturnGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6400
open scoped Classical
open Filter NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice
open Erdos366.MarkerGate Erdos366.RegisterGate Erdos366.LeafScale Erdos366.ShadowGate
open Erdos366.BaseChange Erdos366.TapPrice Erdos366.RemovalGate
open Erdos366.QuotientTerm Erdos366.SplitDigits
open Erdos366.ZeroScale (Data Control arch old_error factor_negligible)


/-- A uniform inverse-power budget for the entire loss. The factor 301
is the marker exponent plus one power for the number of new markers. -/
theorem loss_rate (A : ℝ) (n : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ (C B η ε : ℝ), A+1 ≤ C →
      B^2 * (η+2*ε) ≤ 1 / (G:ℝ)^(A+301) →
      loss G n C B η ε + 1 / (G:ℝ)^A ≤ 4 / (G:ℝ)^A := by
  filter_upwards [Erdos366.RestoreGate.fast A n,eventually_ge_atTop 2] with G ha hg
  intro C B η ε hc h
  have ht : (2:ℝ) ≤ G := by exact_mod_cast hg
  have hp : 0 < (G:ℝ) := by linarith
  have h₁ : (1:ℝ) ≤ G := by linarith
  have hd : 2*(G:ℝ)^(-C) ≤ 1 / (G:ℝ)^A := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    calc
      _ ≤ (G:ℝ)^A * (G:ℝ) := by rw [mul_comm]; gcongr
      _ = (G:ℝ)^(A+1) := (Real.rpow_add_one hp.ne' A).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h₁ hc
  have hm : B^2 * G * marker G * (η+2*ε) ≤ 1 / (G:ℝ)^A := by
    rw [show A + 301 = A + ((301:ℕ):ℝ) by norm_num,Real.rpow_add hp,Real.rpow_natCast,
      ← div_div] at h
    have e := (le_div_iff₀ (show 0 < (G:ℝ)^301 by positivity)).mp h
    exact le_trans (le_of_eq (by unfold marker; ring)) e
  unfold loss
  exact (add_le_add (add_le_add (add_le_add ha hd) hm)
    (le_refl (1 / (G:ℝ)^A))).trans_eq (by ring)

/-- Power-saving return with the measured errors supplied at a chosen rate. -/
theorem power_return (A : ℝ) (n n₀ : ℕ) {C₀ δ e : ℝ}
    (hc : 0 ≤ C₀) (hd : 0 < δ) (he : 0 < e) :
    ∀ᶠ G : ℕ in atTop, ∀ {E β X V : Type} [Field E] [NumberField E]
      [Fintype β] [Fintype X] [Nonempty X] [Fintype V] {N : ℕ}
      (T : Data E β X V N (batch G)),
      Control T G n₀ C₀ δ → 0 < N → 0 < batch G →
      ∀ (R : List (Entry β E)) (C B η : ℝ), 0 ≤ B → 0 ≤ η →
      A+1 ≤ C → B^2 * (η+2*T.ε) ≤ 1 / (G:ℝ)^(A+301) →
      ∀ {P : Factor → Type} (μ : ∀ d, Mean (P d)) (f g H : ∀ d, P d → ℝ)
        (z z' base : Factor → ℝ),
        (∀ d p, Paired T.tag T.R R T.c G n T.M T.κ T.ε C B η T.ω (f d p) (g d p) (H d p)) →
        Mean.Bdd z' → (∀ d, Dominated (μ d) (g d) (z' d)) →
        (dilation (fun d => z d + base d) -
          dilation (fun d => μ d (fun p => f d p + base d))) / e ≤ arch T →
        (dilation z - ∑ a, capacity (batch G) T.tag T.ε (T.R a)) / Erdos366.ZeroScale.units T ≤
        (dilation z' - ∑ a, capacity (batch G) T.tag T.ε (T.R a ++ R)) / Erdos366.ZeroScale.units T +
          4 / (G:ℝ)^A := by

  filter_upwards [return_scale A n n₀ hc hd he,loss_rate A n] with G hr hs
  intro E β X V _ _ _ _ _ _ N T control hN hb R C B η hB hη hC h P μ f g H z z' base pair hz dom pf
  have ret := hr T control hN hb R C B η hB hη μ f g H z z' base pair hz dom pf
  rw [add_assoc] at ret
  exact ret.trans (add_le_add le_rfl (hs C B η T.ε hC h))

end
end Erdos366.ReturnGate
