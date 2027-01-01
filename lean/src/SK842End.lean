import SK837End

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
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
variable {I J C : Type} [Fintype I] [Fintype J]
    (B : I → Band) (u : I → C) (D : J → Band) (v : J → C) {κ : ℝ} (hk : 0 < κ)

def hits842 (P : C → Prop) (x : ℝ) :=
  univ.filter (fun i => P (u i) ∧ x ∈ B i)

theorem mem842 {P : C → Prop} {x : ℝ} {i : I} :
    i ∈ hits842 B u P x ↔ P (u i) ∧ x ∈ B i := by
  simp [hits842]

include hk

theorem count842 (P : C → Prop) (x : ℝ) :
    tally817 univ u (fun i => endpoints837 κ (B i))
      (fun g z => if P g ∧ κ/z ≤ x then 1 else 0) =
    ((hits842 B u P x).card : ℝ) := by
  have ht (i) : (if P (u i) ∧ κ/(κ/(B i).lo) ≤ x then (1:ℝ) else 0) -
      (if P (u i) ∧ κ/(κ/(B i).hi) ≤ x then (1:ℝ) else 0) =
      if P (u i) ∧ x ∈ B i then 1 else 0 := by
    simpa only [threshold837,eq_iff_iff,iff_true] using one837 hk (B i) x True (P (u i))
  refine (sum_congr (show (univ : Finset I) = univ from rfl) (fun i _ => ht i)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem disjoint842
    (he : ∀ F, tally817 univ u (fun i => endpoints837 κ (B i)) F =
      tally817 univ v (fun j => endpoints837 κ (D j)) F)
    (N : C → Prop)
    (hd : ∀ i j, i ≠ j → (N (u i) ↔ N (u j)) → (B i).hi ≤ (B j).lo ∨ (B j).hi ≤ (B i).lo) :
    ∀ i j, i ≠ j → (N (v i) ↔ N (v j)) → (D i).hi ≤ (D j).lo ∨ (D j).hi ≤ (D i).lo := by
  intro i j hij hn
  by_contra! h
  let x := max (D i).lo (D j).lo
  let P := fun g => (N g ↔ N (v i))
  have hcard : (hits842 B u P x).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra e
    obtain ⟨h₁,h₂⟩ := (mem842 B u).mp ha
    obtain ⟨h₃,h₄⟩ := (mem842 B u).mp hb
    rcases hd a b e (h₁.trans h₃.symm) with hr|hr
    · exact h₂.2.not_ge (hr.trans h₄.1)
    exact h₄.2.not_ge (hr.trans h₂.1)
  have eq : (hits842 B u P x).card = (hits842 D v P x).card := by
    have hh := (count842 B u hk P x).symm.trans ((he _).trans (count842 D v hk P x))
    exact_mod_cast hh
  rw [eq] at hcard
  exact hij (card_le_one.mp hcard i
    ((mem842 D v).mpr ⟨Iff.rfl,le_max_left _ _,max_lt (D i).lt h.1⟩) j
    ((mem842 D v).mpr ⟨hn.symm,le_max_right _ _,max_lt h.2 (D j).lt⟩))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.hits842
#print axioms Erdos366.Skeleton.Neutral.mem842
#print axioms Erdos366.Skeleton.Neutral.count842
#print axioms Erdos366.Skeleton.Neutral.disjoint842
