import SK1157Clash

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
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Real Finset Gauss PowerPrice
open scoped BigOperators
set_option maxHeartbeats 4500000
set_option maxRecDepth 65000

variable {K F X A J : Type} [Field K] [Field F] {I : A → Type}
    [Fintype A] [∀ a, Fintype (I a)] [Fintype X] [Nonempty X]
    (R : Rig F X I) (σ : F →+* ℂ)


variable [Fintype J] [Nonempty J]
    {Λ : Type} {H D : Λ → Type} {N : Λ → ℕ}
    [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    (W : ∀ a, Plan692 (H a) (D a) (N a))


theorem radiusMode1157 (t L : ℝ) :
    ∀ᶠ C₀ : ℝ in atTop, 1 ≤ (-log L + 1/2 + C₀) + log t := by
  filter_upwards [eventually_ge_atTop (1/2 + log L - log t)] with u hu
  linarith

/-- At the actual mode M shift, no uniform linear norm budget can
    coexist with retaining the auxiliary penalty in the first state.
    The threshold t is determined before b, the field or the assignment set. -/
theorem impossible1157 (κ r C : ℝ) (hk : 0 < κ) (hr : 0 < r) :
    ∃ t : ℕ, 0 < t ∧ ∀ b : ℕ, t < b →
    ∀ {K F X A J : Type} [Field K] [Field F] {I : A → Type}
      [Fintype A] [∀ a, Fintype (I a)] [Fintype X] [Nonempty X] [Fintype J] [Nonempty J]
      (R : Rig F X I) (σ : F →+* ℂ) (e : K →+* F) (radius : (K →+* ℂ) → Var X I → ℝ)
      (G₀ : (K →+* ℂ) → ℝ) (sign : J → Var X I → Bool)
      (a : A) (i : I a), (∀ x, ‖σ (R.coeff a i x)‖ = 1) →
      r ≤ radius (σ.comp e) (.inl ⟨a,i⟩) → b^2 ≤ Nat.card X →
      R.trial.Arch e radius G₀ sign →
    ∀ {Λ : Type} {H D : Λ → Type} {N : Λ → ℕ}
      [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
      (W : ∀ a, Plan692 (H a) (D a) (N a)) {n : ℕ}
      (y : Layout1106 D N (Var X I) n → ℝ) (M : ℝ),
      (∀ k : Fin (Nat.card X), k.val = b*t →
        let j : Var X I := .inr (a,k)
        y (aux1106 N j) - κ ≤ state1075 y (change1076 W (radius (σ.comp e))) κ b M
          (some (aux1106 N j))) → b*C < G₀ (σ.comp e) := by
  obtain ⟨t,ht,h⟩ := grid1157 κ r C hk hr
  refine ⟨t,ht,?_⟩
  intro b hb K F X A J fK fF I fA fI fX hX fJ hJ R σ e radius G₀ sign a i hu hρ hsize hA
    Λ H D N fD dD W n y M hkeep
  obtain ⟨hs,he⟩ := h b hb
  have hbt := hs.trans_le hsize
  have hc := clash1157 R σ W e radius G₀ sign hA a i hu b t (ht.trans hb) ht hbt κ M hk y
    (hkeep ⟨b*t,hbt⟩ rfl)
  exact lt_of_not_ge fun hG => he _ _ hρ hG hc

theorem charged1157 (m : ℝ) (hm : 0 < m) (t : ℕ) (ht : 0 < t) :
    ∀ᶠ α : ℝ in atTop, ∀ b : ℕ, 0 < b →
      0 < pen (m * exp (-2*α)) b (b*t) := by
  have htp : 0 < (t:ℝ) := by positivity
  filter_upwards [eventually_gt_atTop ((1 + log m - log t)/2)] with α hα
  intro b hb
  have hbp : 0 < (b:ℝ) := by positivity
  unfold pen
  rw [Nat.cast_mul,log_mul hbp.ne' htp.ne',log_mul hbp.ne' (by positivity),
      log_mul hm.ne' (exp_pos _).ne',log_exp]
  exact div_pos (mul_pos (mul_pos hbp htp) (lt_max_of_lt_right (by linarith))) (by positivity)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.radiusMode1157
#print axioms Erdos366.Skeleton.Neutral.impossible1157
#print axioms Erdos366.Skeleton.Neutral.charged1157
