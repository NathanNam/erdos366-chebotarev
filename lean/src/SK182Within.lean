import SK182Tiles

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


open Erdos366.SourceLists Erdos366.ManyBlocks Erdos366.TwoBlocks

/-- Independence on selected rows survives when all the old coordinates can
still be read from the new ones. Neither indexing type needs an order. -/
theorem projectFree182 {K X Y I J : Type} [Field K] [Finite J]
    {A : I → X → K} (B : J → Y → K)
    (h : LinearIndependent K A) (f : J → I) (hf : Function.Injective f)
    (hr : ∀ x, ∃ y, ∀ i, A (f i) x = B i y) : LinearIndependent K B := by
  let := Fintype.ofFinite J
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp (h.comp f hf) c
  funext x
  obtain ⟨y,hy⟩ := hr x
  have hh := congrFun hc y
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Function.comp_apply,hy] at hh ⊢
  exact hh

/-- From a priority test on the actual columns to the recursive block
condition. Empty blocks and skipped labels are allowed. -/
theorem within182 {K J : Type} [Field K] [Finite J] {k m : ℕ}
    (P : Erdos366.ManyBlocks.Plan k m) (r : J → ℕ) (c : J → Fin m → K)
    (hr : ∀ i, r i < k)
    (hz : ∀ i j, r i < owner P j → c i j = 0)
    (hi : ∀ a : ℕ, LinearIndependent K (fun i : {i // r i = a} =>
      fun j : {j // owner P j = a} => c i.val j.val)) :
    Within P r c := by
  induction P generalizing J with
  | one w =>
    have h : ∀ i, r i = 0 := fun i => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hr i))
    refine ⟨h,projectFree182 c (hi 0) (fun i => ⟨i,h i⟩) ?_ ?_⟩
    · intro i j he
      exact congrArg Subtype.val he
    · exact fun j => ⟨j.val,fun _ => rfl⟩
  | @snoc k m n P w ih =>
    have left (j : Fin m) : owner (P.snoc w) (Fin.castAdd n j) = owner P j := by
      simp [owner]
    have right (j : Fin n) : owner (P.snoc w) (Fin.natAdd m j) = k := by
      simp [owner]
    have hlt (i : Side (testLast k r) false) : r i.val < k := by
      have hh := i.property
      simp only [testLast,decide_eq_false_iff_not] at hh
      exact lt_of_le_of_ne (Nat.le_of_lt_succ (hr i.val)) hh
    refine ⟨?_,?_,ih (r ∘ Subtype.val) (front (testLast k r) c) hlt ?_ ?_⟩
    · intro i
      funext j
      exact hz _ _ ((hlt i).trans_eq (right j).symm)
    · let f (i : Side (testLast k r) true) : {i // r i = k} :=
        ⟨i.val,of_decide_eq_true i.property⟩
      refine projectFree182 (back (testLast k r) c) (hi k) f
        (fun _ _ h => Subtype.ext (congrArg (fun i : {i // r i = k} => i.val) h)) ?_
      rintro ⟨j,hj⟩
      revert hj
      refine Fin.addCases (fun x hx => ?_) (fun y _ => ⟨y,fun _ => rfl⟩) j
      have ho := (read_depth P 0 x).1
      exact (ho.ne ((left x).symm.trans hx)).elim
    · exact fun i j hij => hz _ _ (hij.trans_eq (left j).symm)
    · intro a
      let f (i : {i : Side (testLast k r) false // (r ∘ Subtype.val) i = a}) :
          {i // r i = a} := ⟨i.val.val,i.property⟩
      by_cases ha : a < k
      · refine projectFree182 _ (hi a) f ?_ ?_
        · intro x y h
          exact Subtype.ext (Subtype.ext (congrArg (fun i : {i // r i = a} => i.val) h))
        · rintro ⟨j,hj⟩
          revert hj
          refine Fin.addCases (fun x hx => ⟨⟨x,(left x).symm.trans hx⟩,fun _ => rfl⟩)
            (fun y hy => ?_) j
          exact (ha.ne (hy.symm.trans (right y))).elim
      · let : IsEmpty {i : Side (testLast k r) false // (r ∘ Subtype.val) i = a} :=
          ⟨fun i => ha (lt_of_eq_of_lt i.property.symm (hlt i.val))⟩
        exact linearIndependent_empty_type

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.projectFree182
#print axioms Erdos366.Skeleton.Neutral.within182
