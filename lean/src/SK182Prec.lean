import SK178Actual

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


/-- A finite family of floors can use a single precision, then a
single root threshold depending on that precision. -/
theorem common182 {ι : Type} [Finite ι] {A : ι → ℕ → ℕ → Prop}
    (h : ∀ i, ∃ L : ℕ, 0 < L ∧ ∀ l ≥ L, ∃ D : ℕ, l < D ∧ ∀ r ≥ D, A i l r) :
    ∃ (L : ℕ) (R : ℕ → ℕ), ∀ l ≥ L, ∀ r ≥ R l, ∀ i, A i l r := by
  have hw : ∀ᶠ l : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ i, A i l r := by
    simp only [Filter.eventually_all]
    intro i
    obtain ⟨L,_,hl⟩ := h i
    refine eventually_atTop.2 ⟨L,fun l h₁ => ?_⟩
    obtain ⟨D,_,hd⟩ := hl l h₁
    exact eventually_atTop.2 ⟨D,hd⟩
  obtain ⟨L,hL⟩ := eventually_atTop.1 hw
  have hr (l : ℕ) : ∃ D, ∀ r ≥ D, L ≤ l → ∀ i, A i l r := by
    by_cases hl : L ≤ l
    · obtain ⟨D,hD⟩ := eventually_atTop.1 (hL l hl)
      exact ⟨D,fun r h₁ _ => hD r h₁⟩
    · exact ⟨0,fun _ _ h₁ => (hl h₁).elim⟩
  choose R hh using hr
  exact ⟨L,R,fun l h₁ r h₂ => hh l r h₂ h₁⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.common182
