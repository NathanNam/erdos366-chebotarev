import SK187Shift

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

open WindowPrice
variable {E : Type} [Field E] [NumberField E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)

/-- The discrepancy rate used to select a level already suffices for
the much longer interval of the common-shift argument. -/
theorem shiftRate187 {A : ℕ → ℝ}
    (h : Tendsto (fun G : ℕ => A G / (G:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun G : ℕ => A G / (G:ℝ)^6) atTop (𝓝 0) := by
  have hp : Tendsto (fun G : ℕ => (G:ℝ)^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : 5 ≠ 0)).comp tendsto_natCast_atTop_atTop
  apply (h.div_atTop hp).congr'
  filter_upwards with G
  rw [div_div, pow_succ' (G:ℝ) 5]

/-- Uniformity across a varying observation family. The eventual
threshold depends only on A and the fixed range T and tolerance.
In particular both the prefix and the offsets can vary with G. -/
theorem shiftUniform187 {A : ℕ → ℝ}
    (h : Tendsto (fun G : ℕ => A G / (G:ℝ)^6) atTop (𝓝 0))
    {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    ∀ᶠ G : ℕ in atTop, ∀ (K : Type) [Field K] [NumberField K]
      (C : Type) [Fintype C] (r : Readings K C G) (sys : WindowPrice.System K)
      (pr : Finset Nat.Primes) (l mZ : ℕ) (D₀ c t θ : ℝ),
      (∀ u : ℝ, |u| ≤ (G:ℝ)^6/2 →
        |shiftCost187 r sys pr l u - (c + u * shiftSlope187 r pr l mZ D₀)| ≤ A G) →
      |t| ≤ T → 0 ≤ θ → θ ≤ T →
      |shiftCost187 r sys pr l (t+θ) - shiftCost187 r sys pr l t -
        θ * shiftSlope187 r pr l mZ D₀| ≤ ε := by
  have hp : Tendsto (fun G : ℕ => (G:ℝ)^6) atTop atTop :=
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun G : ℕ => 8*T*(A G/(G:ℝ)^6)) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul (8*T)
  filter_upwards [eventually_gt_atTop 0,hp.eventually (eventually_ge_atTop (8*T)),
    hlim.eventually (gt_mem_nhds hε)] with G hG hL hsmall
  intro K _ _ C _ r sys pr l mZ D₀ c t θ henv ht hθ hθ'
  have hsize : 2*T ≤ (G:ℝ)^6/4 := by linarith only [hL]
  have ht' := ht.trans ((show T ≤ 2*T by linarith only [hT]).trans hsize)
  have htθ : |t+θ| ≤ (G:ℝ)^6/4 := by
    have htheta : |θ| ≤ T := by rwa [abs_of_nonneg hθ]
    exact (abs_add_le _ _).trans ((add_le_add ht htheta).trans (by rwa [← two_mul]))
  have hA : 0 ≤ A G :=
    (abs_nonneg _).trans (henv 0 (by rw [abs_zero]; positivity))
  refine (shift187 r sys pr l mZ D₀ hG henv ht' htθ hθ).trans ?_
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ' (by norm_num : (0:ℝ) ≤ 8))
    (div_nonneg hA (by positivity))).trans hsmall.le

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.shiftRate187
#print axioms Erdos366.Skeleton.Neutral.shiftUniform187
