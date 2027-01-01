import SK1606End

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
open scoped BigOperators NumberField
omit [IsGalois ℚ E]
set_option maxHeartbeats 1350000
set_option maxRecDepth 13400
local notation "Y₀" => Extra (Padded d)
local notation "N" => Count d
local notation "J₀" => Fin (Fintype.card (Alphabet d ⊕ Y₀))
variable (e : Fin (Count d) ⊕ (Extra (Padded d)) ≃ (Fin (Fintype.card (Alphabet d ⊕ (Extra (Padded d))))))
    (T : Matrix (Fin (Count d) ⊕ (Extra (Padded d))) (Alphabet d ⊕ (Extra (Padded d))) (𝓞 E))

theorem debit1607 (H : ℝ) (h : Fin N → ℝ) (b : ℝ)
    (g J : J₀ → ℝ) (a : Fin N → ℝ)
    (hg : ∀ i, g (e (.inl (Fin.rev i))) = a i)
    (hJ : ∀ i, J (e (.inl i)) = 0) :
    (∑ j, levels1606 d e H h j * (b + g j - J j)) =
      ∑ i, (H-h i) * (b + a i) := by
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have blank : (∑ i : Y₀, levels1606 d e H h (e (.inr i)) *
      (b + g (e (.inr i)) - J (e (.inr i)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [levels1606]
  rw [blank, add_zero, ← Equiv.sum_comp (Fin.revPerm (n:=N))]
  refine Finset.sum_congr rfl fun i _ => ?_
  change levels1606 d e H h (e (.inl (Fin.rev i))) *
    (b + g (e (.inl (Fin.rev i))) - J (e (.inl (Fin.rev i)))) = _
  rw [hg, hJ, sub_zero]
  simp [levels1606]

theorem debitBound1607 (H : ℝ) (h a b : Fin N → ℝ) (t δ : ℝ)
    (hh : ∀ i, 0 ≤ h i ∧ h i ≤ H) (hd : 0 ≤ δ)
    (he : ∀ i, |a i - b i| ≤ δ) :
    (∑ i, (H-h i) * (t + a i)) ≤
      (∑ i, (H-h i) * (t + b i)) + (N:ℝ) * (H * δ) := by
  have add : (N:ℝ) * (H * δ) = ∑ _ : Fin N, H * δ := by simp
  rw [add, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have he' := (abs_le.mp (he i)).2
  have h₀ := mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr (hh i).2)
  have h₁ := mul_nonneg (hh i).1 hd
  linarith

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.debit1607
#print axioms Erdos366.Skeleton.Neutral.debitBound1607
