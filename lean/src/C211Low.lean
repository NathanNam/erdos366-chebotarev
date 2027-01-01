import U211Realize

namespace Erdos366.Prices.Cut
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Beal.Gauss OAI.NumberTheory.Beal.Cone
open Erdos366.Prices.Interp Erdos366.Prices.Laws
open Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {A X : Type} [Field A] [Finite X] {G : Functional circleWidth (trivAV A)}
variable {L : Layout Plane X} {s : Finset Plane}

/-- Ordinary sum estimate used in Prices 1495 and 1532–1540. Zero
summands need no real bound, since their extended value is bottom. -/
theorem low_sum (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {B : ℝ} {U : ℕ → X → A} {J : Finset ℕ} (hne : ∑ b ∈ J, U b ≠ 0)
    (h : ∀ b ∈ J, U b ≠ 0 → (planar G (trivAV_ultra A)).real L (U b) ≤ B) :
    (planar G (trivAV_ultra A)).real L (∑ b ∈ J, U b) ≤
      B + circleWidth s * Real.log (J.card : ℝ) := by
  let P := G.toPrice (trivAV_ultra A) circleWidth_nonneg circleWidth_singleton
  have he : (∑ b : J, U b.val) = ∑ b ∈ J, U b := Finset.sum_attach J U
  obtain ⟨b,hb,hb'⟩ := P.exists_term_real hs hL
    (T := fun b : J => U b.val) (by rw [he]; exact hne)
  rw [he, Fintype.card_coe] at hb'
  exact hb'.trans (add_le_add_left (h b.val b.property hb) _)

/-- A one-variable cut can have at most nD + 1 discarded exponents. -/
theorem low_sum_range (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {J : Finset ℕ} {n D : ℕ} (hj : J ⊆ Finset.range (n * D + 1))
    {B : ℝ} {U : ℕ → X → A} (hne : ∑ b ∈ J, U b ≠ 0)
    (h : ∀ b ∈ J, U b ≠ 0 → (planar G (trivAV_ultra A)).real L (U b) ≤ B) :
    (planar G (trivAV_ultra A)).real L (∑ b ∈ J, U b) ≤
      B + circleWidth s * Real.log ((n * D + 1 : ℕ) : ℝ) := by
  have hp : 0 < J.card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr fun e => hne (by simp [e]))
  have hl : J.card ≤ n * D + 1 := (Finset.card_le_card hj).trans_eq (Finset.card_range _)
  exact (low_sum hs hL hne h).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hp)
      (Nat.cast_le.mpr hl)) (circleWidth_nonneg s)) _)

end
end Erdos366.Prices.Cut
