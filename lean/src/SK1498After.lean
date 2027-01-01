import SK1497End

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
open Global366.GainLink.Packet
set_option maxHeartbeats 4400000
set_option maxRecDepth 20000

variable {K I B C R : Type} [Fintype K] [CommRing R] [DecidableEq I]
  (w : B ≃ (K → I)) (u : C ≃ (K → I)) (j : K)
  (A A' : K → Matrix I I R) (U : Matrix I I R)

abbrev Part1498 (I : Type) {K : Type} (j : K) := ({i : K // i ≠ j} → I) × I
def within1498 (A : K → Matrix I I R) (U : Matrix I I R) (s t : Part1498 I j) :=
  (∏ k : {i : K // i ≠ j}, A k.val (s.1 k) (t.1 k)) * U s.2 t.2

theorem after1498 (hj : A' j = U) (he : ∀ i, i ≠ j → A' i = A i) :
    ∃ f : C × I ≃ I × Part1498 I j,
      (∀ z, (f z).1 = z.2 ∧ (∀ i, (f z).2.1 i = u z.1 i.val) ∧
        (f z).2.2 = u z.1 j) ∧
      ∀ z y, (∏ k, A' k (u z.1 k) (u y.1 k)) * (1 : Matrix I I R) z.2 y.2 =
        if (f z).1 = (f y).1 then within1498 j A U (f z).2 (f y).2 else 0 := by
  let f := (Equiv.prodComm C I).trans ((Equiv.refl I).prodCongr
    ((u.trans (Equiv.funSplitAt j I)).trans (Equiv.prodComm _ _)))
  refine ⟨f,fun _ => ⟨rfl,fun _ => rfl,rfl⟩,?_⟩
  intro z y
  change _ = if z.2 = y.2 then
    (∏ k : {i : K // i ≠ j}, A k.val (u z.1 k.val) (u y.1 k.val)) *
      U (u z.1 j) (u y.1 j) else 0
  have h : (∏ k : {i : K // i ≠ j}, A' k.val (u z.1 k.val) (u y.1 k.val)) =
      ∏ k : {i : K // i ≠ j}, A k.val (u z.1 k.val) (u y.1 k.val) :=
    Finset.prod_congr rfl fun i _ => by rw [he _ i.property]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ j,hj,h,Matrix.one_apply]
  split <;> simp [mul_comm]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Part1498
#print axioms Erdos366.Skeleton.Neutral.within1498
#print axioms Erdos366.Skeleton.Neutral.after1498
