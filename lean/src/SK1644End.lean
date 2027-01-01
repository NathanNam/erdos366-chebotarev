import SK1632End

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


open scoped BigOperators
set_option maxHeartbeats 500000

theorem commute1644 {J : Type} [Fintype J] (g : ℕ) (d₁ : J → ℕ → ℝ) :
    prefixMean g (fun l => ∑ j, d₁ j l) = ∑ j, prefixMean g (d₁ j) := by
  unfold prefixMean
  rw [Finset.sum_comm,Finset.sum_div]

theorem recover1644 {g : ℕ} (hg : 0 < g) (D : Fin (g^2) → ℕ → ℝ)
    (Δ b : Fin (g^2) → ℝ) (η ε : ℝ)
    (hl : ∀ l : ℕ, 1 ≤ l → l ≤ g^40 →
      (∑ j, Δ j) - (g:ℝ)^2*η ≤ ∑ j, D j l)
    (hu : ∀ j, prefixMean g (D j) ≤ Δ j + (ε + b j + ε)) :
    -(∑ j, b j) / (g:ℝ)^2 ≤ η + 2*ε := by
  have hh : (∑ j, Δ j) - (g:ℝ)^2*η ≤ prefixMean g (fun l => ∑ j, D j l) := by
    unfold prefixMean
    apply (le_div_iff₀ (by positivity : 0 < (g:ℝ)^40)).mpr
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun l : Fin (g^40) => fun _ =>
      hl (l.val+1) (Nat.succ_pos _) l.isLt)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow] at hsum
    rwa [mul_comm]
  rw [commute1644] at hh
  have t := hh.trans (Finset.sum_le_sum (fun j _ => hu j))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow] at t
  rw [div_le_iff₀ (by positivity : 0 < (g:ℝ)^2)]
  linarith

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.commute1644
#print axioms Erdos366.Skeleton.Neutral.recover1644
