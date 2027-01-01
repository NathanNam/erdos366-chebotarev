import SK1599End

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


open Global366.GainLink.Packet
set_option maxHeartbeats 430000

theorem changeMean1609 {g : ℕ} (hg : 0 < g) (a b : ℕ → ℝ) {ε δ : ℝ}
    (hc : ∀ i, a i ≤ b i + δ)
    (h : prefixMean g b ≤ ε) : prefixMean g a ≤ ε + δ := by
  have hd : 0 < (g:ℝ)^40 := by positivity
  unfold prefixMean at *
  apply (div_le_iff₀ hd).mpr
  calc
    _ ≤ ∑ i : Fin (g^40), (b (i.val+1) + δ) := Finset.sum_le_sum fun _ _ => hc _
    _ = (∑ i : Fin (g^40), b (i.val+1)) + δ * (g:ℝ)^40 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, mul_comm ((g:ℝ)^40)]
    _ ≤ _ := by rw [add_mul]; exact add_le_add_left ((div_le_iff₀ hd).mp h) _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.changeMean1609
