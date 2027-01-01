import SK1653End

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


open Finset
variable {A : Type} [Fintype A] {N : ℕ}

def credit1663 (gain : Fin N → ℝ) (last : {i // 0 < gain i} → A) (a : A) : ℝ :=
  ∑ i : {i // 0 < gain i}, if last i = a then gain i.val else 0

omit [Fintype A] in
theorem pivotCredit1663 (gain : Fin N → ℝ) (last : {i // 0 < gain i} → A)
    (hi : Function.Injective last) (i : {i // 0 < gain i}) :
    credit1663 gain last (last i) = gain i.val := by
  unfold credit1663
  rw [sum_eq_single_of_mem i (mem_univ i),ite_eq_left rfl]
  intro j _ hj
  exact ite_eq_right (fun he => hj (hi he))

theorem totalCredit1663 (gain : Fin N → ℝ) (last : {i // 0 < gain i} → A) :
    (∑ a, credit1663 gain last a) = ∑ i ∈ univ.filter (fun i => 0 < gain i), gain i := by
  unfold credit1663
  rw [sum_comm,Finset.sum_subtype _ (p := fun i => 0 < gain i) (fun _ => by simp)]
  · simp
  · infer_instance

omit [Fintype A] in
theorem rangeCredit1663 (gain : Fin N → ℝ) (last : {i // 0 < gain i} → A)
    (hi : Function.Injective last) {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ i, gain i ≤ H/2) (a : A) (G : ℕ) :
    0 ≤ credit1663 gain last a / (G:ℝ)^2 ∧
      credit1663 gain last a / (G:ℝ)^2 ≤ H / (2 * (G:ℝ)^2) := by
  have h₀ : 0 ≤ credit1663 gain last a ∧ credit1663 gain last a ≤ H/2 := by
    by_cases ha : ∃ i, last i = a
    · obtain ⟨i,rfl⟩ := ha
      rw [pivotCredit1663 gain last hi i]
      exact ⟨i.property.le,h _⟩
    · have hz : credit1663 gain last a = 0 := by
        exact sum_eq_zero fun i _ => ite_eq_right fun he => ha ⟨i,he⟩
      rw [hz]
      exact ⟨le_rfl,by positivity⟩
  rw [← div_div]
  exact ⟨div_nonneg h₀.1 (by positivity),div_le_div_of_nonneg_right h₀.2 (by positivity)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.credit1663
#print axioms Erdos366.Skeleton.Neutral.pivotCredit1663
#print axioms Erdos366.Skeleton.Neutral.totalCredit1663
#print axioms Erdos366.Skeleton.Neutral.rangeCredit1663
