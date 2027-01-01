import DA12Closing
import DA12Gap

namespace Erdos366.Phases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Real

open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.RegisterGate Erdos366.SplitDigits Erdos366.BatchGate
open Erdos366.UniformStep Erdos366.RunFactors
variable {β E : Type} [Field E] [NumberField E] {H G : ℕ}

/-- A single set of translations works for all symbols, all orderings
of their exact nominal completions, and all later list comparisons. -/
theorem schedule (k : ℕ) (C : ℝ) :
    ∀ᶠ G : ℕ in atTop,
    ∃ m : Circles k → ℕ, (∀ i, 0 < m i) ∧
      (Pairwise fun i j => Nat.Coprime (m i) (m j)) ∧
      (∀ i, target k G (log G) i ≤ pad G/100*m i ∧
            pad G/100*m i ≤ target k G (log G) i+1) ∧
      ∀ R : Circles k → ℝ, (∀ i, |R i - pad G/100*m i| ≤ grain G) →
      ∀ H : ℕ, (H:ℝ) ≤ C*(G:ℝ)^3 →
      ∀ x : Fin H → Fin (k+1) → ℝ, (∀ j s, 0 ≤ x j s ∧ x j s < R (some s)) →
      ∃ t : Fin H → ℝ, Positions G (log G) R x t ∧
        (∀ {β E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
          {s : Fin (k+1)} {V : ℝ} {p : ℕ} {B : List (Raw H β E)},
          R (some s) = log p → p.Prime → Split E p → Nonempty (PPlace E p) →
          log p ≤ V → Tiles (fun j => x j s) (log p) B →
          Closing G V p (B.map (shift t)) ∧
          ∃ a : β → Erdos366.DigitPrice.Multiplier E,
            Slot G V p (B.map (shift t)) a ∧ ∀ i, ((a i).value : E) = (p:E)) ∧
        (∀ {β E K : Type} [Field E] [NumberField E] {c : β → ℝ}
          {B : List (Raw H β E)} {A : K → List (Raw H β E)},
          (∀ l, 0 < c l) → (∀ l, |log (c l)| ≤ (G:ℝ)/2) →
          (∀ a, ∀ r ∈ A a, Local G r.2) → (∀ r ∈ B, Local G r.2) →
          (∀ a, ∀ r ∈ A a, ∀ b ∈ B, b.1 < r.1) →
          Separate G c (fun a => (A a).map (shift t)) (B.map (shift t))) := by
  filter_upwards [log_large 100,log_large ((exponent k:ℝ)+2),
    log_large (k+1),log_large k.factorial,log_large C,eventually_ge_atTop (1:ℕ)]
    with G hl hb hk hf hc hG
  have gp : 0 < (G:ℝ) := by exact_mod_cast Nat.lt_of_succ_le hG
  have le : log G ≤ G := by linarith only [log_le_sub_one_of_pos gp]
  obtain ⟨m,pos,pair,bands,all⟩ := sites k (exp_log gp) hl hb (hk.trans le) (hf.trans le)
  refine ⟨m,pos,pair,bands,?_⟩
  intro R near H hH x ph
  have h : (H:ℝ) ≤ (G:ℝ)^4 := hH.trans (by
    rw [pow_succ' _ 3]
    exact mul_le_mul_of_nonneg_right (hc.trans le) (by positivity))
  obtain ⟨t,placed⟩ := all R near H h x ph
  refine ⟨t,placed,?_,?_⟩
  · intro β E _ _ _ s V p B eq hp sp v lv tile
    have he : ∀ j, ∃ q : ℕ, |t j - (x j s + q*log p)| < pad G/50 := by
      intro j
      rw [← eq]
      exact placed.2.2.2 j s
    have installed := install hp sp v lv he tile
    exact ⟨installed,closing_factor installed⟩
  · intro β E K _ _ c B A posc small old step order
    exact gap_install posc small placed.2.1 old step order

end
end Erdos366.Phases
