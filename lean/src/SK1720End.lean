import SK1701End
import SK1700End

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


open Erdos366.BatchGate Finset
open scoped NumberField BigOperators
set_option maxHeartbeats 760000
set_option maxRecDepth 13500
variable {v : FinPlace E} {κ a u : ℝ} (Z : ScaledModel v κ)
    {A : Type} [Fintype A] (V : Readings E A G)
    (X : V.Ω → 𝓞 E) (R : Read Z.series (fun _ => V.env))

theorem padded1720 (g : Gal(E/ℚ)) (r s : ℕ) (D : Band) (hκ : 0 < κ) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (ht : V.env.Typed V.out X) (htap : Read.tap (up a) (fun _ => X) ≤ R)
    {m : ℕ} (w : Fin m → ℝ)
    (h : ∀ i : Fin m, w i ∈ Set.Icc 0 u ∧ jet1559 V Z g (i.val+1) r s D (a+w i) X ≤ R) :
    ∀ i : Fin (max 1 m), pad1693 w i ∈ Set.Icc 0 u ∧
      jet1559 V Z g (i.val+1) r s D (a+pad1693 w i) X ≤ R := by
  intro i
  by_cases hi : i.val < m
  · rw [pad1693,dite_eq_left hi]
    exact h ⟨i.val,hi⟩
  rw [outside1693 w i (le_of_not_gt hi),add_zero]
  exact ⟨⟨le_rfl,hu⟩,(tap1559 V hκ D.pos ha X ht).trans htap⟩

omit [IsGalois ℚ E] in
theorem indexed1720 {N : ℕ} (q : Fin (G^2) → Fin N → ℕ)
    (hq : Function.Injective (fun i : Fin (G^2) × Fin N => q i.1 i.2))
    (f : ∀ j i, PPlace E (q j i) → ℝ) (w : residueSlots1672 E (aux1680 q) → ℝ)
    (hw : ∀ j i t, w (reindex1686 q E hq ⟨j,i,t⟩) = f j i t)
    (h : ∀ j i, ∀ t : PPlace E (q j i), f j i t ∈ Set.Icc 0 u ∧
      Read.tap (up (a+f j i t)) (fun _ y => residueMap t.val (X y)) ≤ R) :
    ∀ t, w t ∈ Set.Icc 0 u ∧ Read.tap (up (a+w t)) (fun _ y => residueMap t.2.val (X y)) ≤ R := by
  intro t
  obtain ⟨⟨j,i,p⟩,rfl⟩ := (reindex1686 q E hq).surjective t
  rw [hw]
  exact h j i p

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.padded1720
#print axioms Erdos366.Skeleton.Neutral.indexed1720
