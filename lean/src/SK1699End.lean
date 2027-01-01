import SK1633End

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
open scoped BigOperators NumberField NNRat
set_option maxHeartbeats 720000
set_option maxRecDepth 15500
omit [IsGalois ℚ E]
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀
local notation "U₀" => Tail (Padded d) (Coord n S) ⊕ Y₀

theorem logFactors1699 (p₀ : ℕ → ℕ) (G : ℕ) :
    (∑ i : U₀, Real.log (factors (scaledMass D₀) (reserveDepth D₀ p₀ G)
      (reduced1633 d Y₀ i))) =
      -(Fintype.card (Current d) : ℝ) * reserveDepth d p₀ G := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ _ : Coord n S, Real.log 1) +
    (∑ _ : Current d, Real.log (Real.exp (-reserveDepth d p₀ G))) +
    (∑ _ : Y₀, Real.log 1) = _
  simp only [Real.log_one,Real.log_exp,Finset.sum_const_zero,zero_add,add_zero,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_neg,neg_mul]

theorem average1699 {U : Type} [Fintype U] {n₀ : ℕ} (hn : 0 < n₀)
    (width : Fin n₀ → ℝ) (b R e : ℝ) (q savings : U → ℝ)
    (outMass : ℝ) (hm : 0 < outMass) (G : ℕ) :
    (∑ i : (Fin n₀ × U) × Fin (batch G),
      outMass * (b * (width i.1.1 + e * q i.1.2 + R) - savings i.1.2)) /
      ((n₀:ℝ) * (batch G:ℝ) * outMass) =
    b * ((Fintype.card U:ℝ) * ((𝔼 a, width a) + R) + e * ∑ j, q j) - ∑ j, savings j := by
  have hb : 0 < (batch G:ℝ) := batch_pos G
  have hn' : 0 < (n₀:ℝ) := Nat.cast_pos.mpr hn
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.expect_eq_sum_div_card]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  field_simp
  ring

theorem account1699 (p₀ : ℕ → ℕ) (G : ℕ) {n₀ : ℕ} (hn : 0 < n₀)
    (width : Fin n₀ → ℝ) (b R : ℝ) (savings : U₀ → ℝ) (outMass : ℝ) (hm : 0 < outMass) :
    (∑ i : (Fin n₀ × U₀) × Fin (batch G),
      outMass * (b * (width i.1.1 + (Module.finrank ℚ E:ℝ) *
        Real.log (factors (scaledMass D₀) (reserveDepth D₀ p₀ G)
          (reduced1633 d Y₀ i.1.2)) + R) - savings i.1.2)) /
      ((n₀:ℝ) * (batch G:ℝ) * outMass) =
    b * ((Fintype.card U₀:ℝ) * ((𝔼 a, width a) + R) -
       (Fintype.card (Current d):ℝ) * (Module.finrank ℚ E:ℝ) * reserveDepth d p₀ G) -
      ∑ j, savings j := by
  refine (average1699 hn width b R (Module.finrank ℚ E:ℝ)
    (fun i => Real.log (factors (scaledMass D₀) (reserveDepth D₀ p₀ G)
      (reduced1633 d Y₀ i))) savings outMass hm G).trans ?_
  rw [logFactors1699]
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.logFactors1699
#print axioms Erdos366.Skeleton.Neutral.average1699
#print axioms Erdos366.Skeleton.Neutral.account1699
