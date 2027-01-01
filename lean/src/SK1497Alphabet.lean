import SK1495End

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

theorem expand1497 {B I J : Type} [Fintype I] [Fintype J] {G : ℕ} (hg : 0 < G)
    (word : B ≃ (Fin (G-1) → I)) (r : J ≃ I) (X H : ℝ)
    (a : Fin (G-1) → I → ℝ) (h : J → ℝ)
    (ha : ∀ i j, 0 ≤ a i j ∧ a i j ≤ H) (hh : ∀ j, 0 ≤ h j ∧ h j ≤ H) :
    ∃ (K : Type) (_ : Fintype K) (v : K → I → ℝ) (e : B × J ≃ (K → I)),
      Fintype.card K ≤ G ∧ (∀ i j, 0 ≤ v i j ∧ v i j ≤ H) ∧
      ∀ z, (X + ∑ i, a i (word z.1 i)) + h z.2 = X + ∑ i, v i (e z i) := by
  let v : Fin (G-1) ⊕ Unit → I → ℝ := Sum.elim a (fun _ j => h (r.symm j))
  let e : B × J ≃ (Fin (G-1) ⊕ Unit → I) := {
    toFun := fun z => Sum.elim (word z.1) (fun _ => r z.2)
    invFun := fun f => (word.symm (fun i => f (.inl i)), r.symm (f (.inr ())))
    left_inv := by
      rintro ⟨b,j⟩
      simp
    right_inv := by
      intro f
      funext i
      rcases i with i|⟨⟩ <;> simp }
  refine ⟨_,inferInstance,v,e,?_,?_,?_⟩
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  · rintro (i|i) j
    · exact ha i j
    · exact hh (r.symm j)
  intro z
  rw [Fintype.sum_sum_type]
  simp [e,v,add_assoc]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.expand1497
