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

theorem fiber1498 {K I B R : Type} [Fintype K] [CommRing R] [DecidableEq I]
    (w : B ≃ (K → I)) (j : K) (A : K → Matrix I I R) (U : Matrix I I R) (idj : A j = 1) :
    ∃ e : B × I ≃ I × ({i : K // i ≠ j} → I) × I,
      (∀ z, (e z).1 = w z.1 j ∧ (∀ i, (e z).2.1 i = w z.1 i.val) ∧ (e z).2.2 = z.2) ∧
      ∀ z y, (∏ k, A k (w z.1 k) (w y.1 k)) * U z.2 y.2 =
        if (e z).1 = (e y).1 then
          (∏ k : {i : K // i ≠ j}, A k.val ((e z).2.1 k) ((e y).2.1 k)) *
            U (e z).2.2 (e y).2.2
        else 0 := by
  let e := ((w.trans (Equiv.funSplitAt j I)).prodCongr (Equiv.refl I)).trans
    (Equiv.prodAssoc _ _ _)
  refine ⟨e,fun _ => ⟨rfl,fun _ => rfl,rfl⟩,?_⟩
  intro z y
  change _ = if w z.1 j = w y.1 j then
    (∏ k : {i : K // i ≠ j}, A k.val (w z.1 k.val) (w y.1 k.val)) * U z.2 y.2 else 0
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j, idj, Matrix.one_apply]
  split <;> simp


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fiber1498
