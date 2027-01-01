import SK350Pick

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
variable {I J B : Type} [Fintype I] [Fintype J] [Fintype B]
set_option maxHeartbeats 950000

/-- The reference array may be different for each test. At each free
column, either the inequality already holds for every replacement,
or a designated direction has the old value as its slope. -/
theorem columns350 (r : J → B → I) (F : J → (B → I → ℂ) → ℂ)
    (q : J → B → I → ℂ)
    (h : ∀ j b (w : B → I → ℂ), w b = q j b →
      (∀ x, ‖F j w‖ ≤ ‖F j (Function.update w b x)‖) ∨
      (∀ x y : I → ℂ, (∀ i, i ≠ r j b → x i = y i) →
        F j (Function.update w b x) - F j (Function.update w b y) =
          (x (r j b) - y (r j b)) * F j w)) :
    ∃ a : B → I → Cell350 J, ∀ j, ‖F j (q j)‖ ≤ ‖F j (fun b => lift350 ∘ a b)‖ := by
  have step (s : Finset B) : ∃ w : J → B → I → ℂ,
      (∀ j, ‖F j (q j)‖ ≤ ‖F j (w j)‖) ∧
      (∀ b ∈ s, ∃ a : I → Cell350 J, ∀ j, w j b = lift350 ∘ a) ∧
      ∀ b ∉ s, ∀ j, w j b = q j b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨q,fun _ => le_rfl,by simp,fun _ _ _ => rfl⟩
    | @insert b s hb ih =>
      obtain ⟨w,hw,hold,hnew⟩ := ih
      obtain ⟨v,hv⟩ := pick350 (fun j => r j b)
        (fun j x => F j (Function.update (w j) b x)) (fun j => F j (w j))
        (fun j => h j b (w j) (hnew b hb j))
      refine ⟨fun j => Function.update (w j) b (lift350 ∘ v),fun j => (hw j).trans (hv j),?_,?_⟩
      · intro l hl
        rcases mem_insert.mp hl with rfl|he
        · exact ⟨v,fun j => Function.update_self ..⟩
        obtain ⟨a,ha⟩ := hold l he
        have hn : l ≠ b := fun e => hb (e ▸ he)
        exact ⟨a,fun j => (Function.update_of_ne hn _ _).trans (ha j)⟩
      · intro l hl j
        have hn : l ≠ b := fun e => hl (mem_insert.mpr (Or.inl e))
        exact (Function.update_of_ne hn _ _).trans (hnew l (fun hh => hl (mem_insert_of_mem hh)) j)
  obtain ⟨w,hw,he,_⟩ := step univ
  choose a ha using fun b => he b (mem_univ b)
  refine ⟨a,fun j => ?_⟩
  rw [← show w j = fun b => lift350 ∘ a b from funext fun b => ha b j]
  exact hw j

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.columns350
