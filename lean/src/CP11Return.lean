import CP11Point
import CP11Average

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

/-- Return to scale zero for paired bills. Mode M is stated on totals including
the common pure tap background. The enlarged side needs only domination.
No comparison of the positive costs, real representatives or common bound
on the population of old prices is supplied as an input. -/
theorem return_scale (A : ℝ) (n n₀ : ℕ) {C₀ δ e : ℝ}
    (hc : 0 ≤ C₀) (hd : 0 < δ) (he : 0 < e) :
    ∀ᶠ G : ℕ in atTop, ∀ {E β X V : Type} [Field E] [NumberField E]
      [Fintype β] [Fintype X] [Nonempty X] [Fintype V] {N : ℕ}
      (T : Data E β X V N (batch G)),
      Control T G n₀ C₀ δ → 0 < N → 0 < batch G →
      ∀ (R : List (Entry β E)) (C B η : ℝ), 0 ≤ B → 0 ≤ η →
      ∀ {P : Factor → Type} (μ : ∀ d, Mean (P d)) (f g H : ∀ d, P d → ℝ)
        (z z' base : Factor → ℝ),
        (∀ d p, Paired T.tag T.R R T.c G n T.M T.κ T.ε C B η T.ω (f d p) (g d p) (H d p)) →
        Mean.Bdd z' → (∀ d, Dominated (μ d) (g d) (z' d)) →
        (dilation (fun d => z d + base d) -
          dilation (fun d => μ d (fun p => f d p + base d))) / e ≤ arch T →
        (dilation z - ∑ a, capacity (batch G) T.tag T.ε (T.R a)) / Erdos366.ZeroScale.units T ≤
        (dilation z' - ∑ a, capacity (batch G) T.tag T.ε (T.R a ++ R)) / Erdos366.ZeroScale.units T +
          loss G n C B η T.ε + 1 / (G:ℝ)^A := by
  filter_upwards [factor_negligible (δ := δ) (C := C₀) A n₀ he] with G rate
  intro E β X V _ _ _ _ _ _ N T control hN hb R C B η hB hη P μ f g H z z' base pair hz dom pf
  let a := ∑ i, capacity (batch G) T.tag T.ε (T.R i)
  let b := ∑ i, capacity (batch G) T.tag T.ε (T.R i ++ R)
  let k := loss G n C B η T.ε
  have hw := control.ref
  have hu : 0 < Erdos366.ZeroScale.units T := by unfold Erdos366.ZeroScale.units; positivity
  have pos : 0 < (Fintype.card (Fin N):ℝ) * batch G * T.ω := by
    rw [Fintype.card_fin]; exact hu
  have step : ∀ d p, 0 ≤ f d p ∧ 0 ≤ g d p ∧
      f d p ≤ g d p + (a - b + k * Erdos366.ZeroScale.units T) := by
    intro d p
    obtain ⟨lo,hi,_,h⟩ := pointwise (pair d p) control.eps hη hw hB pos
    rw [Fintype.card_fin] at h
    change (f d p - a) / Erdos366.ZeroScale.units T ≤ (g d p - b) / Erdos366.ZeroScale.units T + k at h
    rw [div_le_iff₀ hu,add_mul,div_mul_cancel₀ _ hu.ne'] at h
    exact ⟨lo,hi,by linarith only [h]⟩
  have up := (two_means μ dilation f g z' _ step dom hz).2
  rw [cancel_taps] at pf
  have low := old_error control hc hd he rate pf
  change (dilation z - a) / Erdos366.ZeroScale.units T ≤ (dilation z' - b) / Erdos366.ZeroScale.units T + k + 1 / (G:ℝ)^A
  rw [div_le_iff₀ hu,add_mul,add_mul,div_mul_cancel₀ _ hu.ne']
  linarith only [up,low]


end
end Erdos366.ReturnGate
