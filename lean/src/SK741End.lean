import SK691End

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


open Erdos366.Chain Erdos366.Affine
variable {D : Type} [Fintype D] [DecidableEq D] {N : ℕ}
    (b : Fin N → Link (D ⊕ (Fin N × D)) D)
    (hb : ∀ j i, (b j).e i = Sum.inr (j,i))
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

omit [Fintype D] [DecidableEq D] in
theorem index741 {m : ℕ} (h : m = N) :
    Function.Bijective (Sum.elim (Sum.inl : D → D ⊕ (Fin N × D))
      (fun p : Fin m × D => Sum.inr (Fin.cast h p.1,p.2))) := by
  subst m
  have he : Sum.elim (Sum.inl : D → D ⊕ (Fin N × D))
      (fun p : Fin N × D => Sum.inr (Fin.cast rfl p.1,p.2)) = id := by
    funext p
    cases p <;> rfl
  rw [he]
  exact Function.bijective_id

include hb in
theorem labels741 :
    Function.Bijective (Erdos366.Affine.label (List.ofFn b) Sum.inl) := by
  let h : (List.ofFn b).length = N := List.length_ofFn
  have he : Erdos366.Affine.label (List.ofFn b) Sum.inl =
      Sum.elim (Sum.inl : D → D ⊕ (Fin N × D))
        (fun p : Fin (List.ofFn b).length × D => Sum.inr (Fin.cast h p.1,p.2)) := by
    funext p
    rcases p with i | ⟨j,i⟩
    · rfl
    change ((List.ofFn b).get j).e i = Sum.inr (Fin.cast h j,i)
    have hget : (List.ofFn b).get j = b (Fin.cast h j) := by
      rw [List.get_eq_getElem,List.getElem_ofFn]
      rfl
    rw [hget,hb]
  rw [he]
  exact index741 h

variable (head : D → ℝ) (step : Fin N → D → ℝ)

include hb in
theorem realize741 :
    let bs := List.ofFn b
    let h : bs.length = N := List.length_ofFn
    ∃ ρ : D ⊕ (Fin N × D) → ℝ, (∀ i, ρ (Sum.inl i) = head i) ∧
      (∀ (j : Fin bs.length) i, ρ ((bs.get j).e i) = step (Fin.cast h j) i) ∧
      ∀ i j, track691 bs Sum.inl ρ i j =
        Fin.cases (head i) (fun k : Fin bs.length => step (Fin.cast h k) i) j := by
  intro bs h
  let r := fun k : Fin bs.length => step (Fin.cast h k)
  let ρ := assemble662 (labels741 b hb) head r
  have h₀ (i) : ρ (Sum.inl i) = head i :=
    label662 (labels741 b hb) head r (.inl i)
  have h₁ (j : Fin bs.length) (i) : ρ ((bs.get j).e i) = r j i :=
    label662 (labels741 b hb) head r (.inr (j,i))
  refine ⟨ρ,h₀,h₁,?_⟩
  intro i j
  cases j using Fin.cases with
  | zero => exact h₀ i
  | succ j => exact h₁ j i

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.index741
#print axioms Erdos366.Skeleton.Neutral.labels741
#print axioms Erdos366.Skeleton.Neutral.realize741
