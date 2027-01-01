import SK1641End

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
set_option maxHeartbeats 560000

theorem sweep1660 {ι : Type} {u : Ultrafilter ι} {J : Type} [Fintype J] [Nonempty J]
    (N W V price η : ℝ) (hN : 0 < N) (F Δ : J → ℝ)
    (D : J → Asymptotic u) (D₀ : Asymptotic u)
    (ends : ∀ j, D j ≤ Asymptotic.const u (N * F j / 2))
    (avg : D₀ ≤ (Fintype.card J:ℝ)⁻¹ • ∑ j, D j)
    (gain : Asymptotic.const u (N * W - price) ≤ D₀)
    (cost : price/N ≤ V - ((∑ j, Δ j)/(Fintype.card J:ℝ) - η)/2) :
    (∑ j, Δ j) - (Fintype.card J:ℝ)*η ≤ ∑ j, (F j - 2 * (W - V)) := by
  have hn : 0 < (Fintype.card J:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htot := gain.trans (avg.trans (smul_le_smul_of_nonneg_left
    (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => ends j)) (inv_nonneg.mpr hn.le)))
  rw [← map_sum,← map_smul,Asymptotic.const_le,smul_eq_mul,← Finset.sum_div,
    ← Finset.mul_sum] at htot
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp at cost htot
  apply le_of_mul_le_mul_left _ hN
  linarith only [cost,htot]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sweep1660
