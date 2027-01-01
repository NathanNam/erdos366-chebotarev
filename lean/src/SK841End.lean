import SK802End
import Mathlib.Data.Fin.Tuple.Sort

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


open Erdos366.Register Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 23000
variable {I : Type} [Fintype I] {k : ℕ}

theorem sort841 (hc : Fintype.card I = k) (a b : I → ℝ) (hw : ∀ i, a i < b i)
    (hs : ∀ i, b i < 0 ∨ 0 < a i)
    (hp : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    ∃ (s : Spacing.Data k) (σ : I ≃ Fin k),
      (∀ i, s.a (σ i) = a i) ∧ (∀ i, s.b (σ i) = b i) := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  let t := (Tuple.sort (a ∘ e)).trans e
  have hm : Monotone (a ∘ t) := Tuple.monotone_sort (a ∘ e)
  have ho (i j : Fin k) (he : i.val+1 = j.val) : b (t i) ≤ a (t j) := by
    have hij : i < j := Fin.lt_def.mpr (by omega)
    rcases hp _ _ (t.injective.ne hij.ne) with h|h
    · exact h
    exact ((hw (t j)).not_ge (h.trans (hm hij.le))).elim
  let s : Spacing.Data k :=
    ⟨a ∘ t,b ∘ t,fun i => hw (t i),fun i => hs (t i),ho⟩
  exact ⟨s,t.symm,fun i => congrArg a (t.apply_symm_apply i),fun i => congrArg b (t.apply_symm_apply i)⟩

theorem signed841 (hc : Fintype.card I = k) (p q : I → ℝ) (N : I → Prop)
    [DecidablePred N] (h₀ : ∀ i, 0 < q i) (hw : ∀ i, q i < p i)
    (hd : ∀ i j, i ≠ j → (N i ↔ N j) → p i ≤ q j ∨ p j ≤ q i) :
    ∃ (s : Spacing.Data k) (σ : I ≃ Fin k),
      (∀ i, s.p (σ i) = p i) ∧ (∀ i, s.q (σ i) = q i) ∧
      (∀ i, s.b (σ i) < 0 ↔ N i) := by
  let a := fun i => if N i then -p i else q i
  let b := fun i => if N i then -q i else p i
  have hp (i) := (h₀ i).trans (hw i)
  have h₁ (i) : a i < b i := by
    unfold a b
    split
    · exact neg_lt_neg (hw i)
    exact hw i
  have h₂ (i) : b i < 0 ∨ 0 < a i := by
    unfold b a
    split
    · exact Or.inl (neg_neg_of_pos (h₀ i))
    exact Or.inr (h₀ i)
  have h₃ (i j) (h : i ≠ j) : b i ≤ a j ∨ b j ≤ a i := by
    unfold b a
    by_cases hi : N i <;> by_cases hj : N j
    · simpa only [ite_eq_left hi,ite_eq_left hj,neg_le_neg_iff,or_comm] using
        hd i j h (iff_of_true hi hj)
    · rw [ite_eq_left hi,ite_eq_right hj]
      exact .inl ((neg_neg_of_pos (h₀ i)).le.trans (h₀ j).le)
    · simp only [ite_eq_right hi,ite_eq_left hj]
      exact .inr ((neg_neg_of_pos (h₀ j)).le.trans (h₀ i).le)
    simpa only [ite_eq_right hi,ite_eq_right hj] using hd i j h (iff_of_false hi hj)
  obtain ⟨s,σ,ha,hb⟩ := sort841 hc a b h₁ h₂ h₃
  have hn (i) : s.b (σ i) < 0 ↔ N i := by
    rw [hb]
    by_cases hi : N i <;> simp [b,hi,h₀ i,(hp i).not_gt]
  refine ⟨s,σ,?_,?_,hn⟩
  · intro i
    unfold Spacing.Data.p
    split
    · next h => simp [ha,a,(hn i).mp h]
    · next h => simp [hb,b,mt (hn i).mpr h]
  intro i
  unfold Spacing.Data.q
  split
  · next h => simp [hb,b,(hn i).mp h]
  · next h => simp [ha,a,mt (hn i).mpr h]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sort841
#print axioms Erdos366.Skeleton.Neutral.signed841
