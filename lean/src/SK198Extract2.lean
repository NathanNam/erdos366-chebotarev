import SK198Extract1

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


open Erdos366.Layer Erdos366.Flag Erdos366.BlockFlag Erdos366.Split
open Erdos366.HeadBlock Erdos366.TwoBlocks Erdos366.ManyBlocks
open Global366.Jet OAI.NumberTheory.Beal.Jets
variable {A ι : Type} [CommRing A] {k m a : ℕ}

/-- Extract a physical block once, before choosing the row list or
the frequency. The submatrix uses the same indices on both axes. -/
theorem extract198 (B : Erdos366.ManyBlocks.Plan k m) (X : Bases A B) (j : ℕ) (hj : j < k) :
    ∃ (l : ℕ) (e : Fin l ≃ {i // owner B i = j}) (Q : UnitBasis A l),
    Q.val = (assemble B X).val.submatrix (Subtype.val ∘ e) (Subtype.val ∘ e) ∧
    ∀ {p : Nat.Primes} {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
      (φ : A →+* (prism p).R F) {J : Type} [Fintype J] (τ : J → Erdos366.Layer.Slot p F)
      (q r : J → ℕ) (c : J → Fin m → F), Triangular B τ r c →
      Independent (τ ∘ Subtype.val) (fun i : {i // r i = j} => fun x => c i.val (e x).val) ∧
      ∀ u : ℝ, pieceCost B φ X τ q r c j u =
        signedCost (τ ∘ Subtype.val) (q ∘ Subtype.val) (outside φ Q.val Q.property)
          (fun i : {i // r i = j} => fun x => c i.val (e x).val)
          (fun x => u * Erdos366.ManyBlocks.shifted B 0 (e x).val) := by
  induction B with
  | @one m w =>
    have h : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    subst j
    let e : Fin m ≃ {i // owner (.one w) i = 0} :=
      ⟨fun i => ⟨i,rfl⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
    refine ⟨m,e,X,rfl,?_⟩
    intro p F _ _ _ φ J _ τ q r c ht
    let f := onlyRows198 r ht.1
    refine ⟨independent_reindex f τ c ht.2,fun u => ?_⟩
    have hw : (fun x => u * Erdos366.ManyBlocks.shifted (.one w) 0 (e x).val) = fun x => u * w x := by
      funext x
      simp [Erdos366.ManyBlocks.shifted,e]
    rw [hw]
    exact (Erdos366.Transport.signed_reindex f τ q (outside φ X.val X.property) c
      ht.2 (fun x => u * w x)).symm
  | @snoc k m l B w ih =>
    by_cases h : j = k
    · subst j
      let e := lastCols198 B w
      refine ⟨l,e,X.2,?_,?_⟩
      · ext y z
        exact (two_entry (assemble B X.1).val X.2.val (.inr y) (.inr z)).symm
      intro p F _ _ _ φ J _ τ q r c ht
      let f := lastRows198 r k
      refine ⟨independent_reindex f _ _ ht.2.1,fun u => ?_⟩
      have hw : (fun x => u * Erdos366.ManyBlocks.shifted (B.snoc w) 0 (e x).val) = fun x => u * w x := by
        funext x
        change u * Erdos366.ManyBlocks.shifted (B.snoc w) 0 (Fin.natAdd m x) = _
        simp [Erdos366.ManyBlocks.shifted]
      rw [pieceCost,ite_eq_left rfl,hw]
      exact (Erdos366.Transport.signed_reindex f (τ ∘ Subtype.val) (q ∘ Subtype.val)
        (outside φ X.2.val X.2.property) (back (testLast k r) c) ht.2.1 (fun x => u * w x)).symm
    · have hj' := lt_of_le_of_ne (Nat.le_of_lt_succ hj) h
      obtain ⟨a,g,Q,hQ,hread⟩ := ih X.1 hj'
      let e := g.trans (firstCols198 B w j hj')
      refine ⟨a,e,Q,?_,?_⟩
      · rw [hQ]
        ext y z
        exact (two_entry (assemble B X.1).val X.2.val (.inl (g y).val) (.inl (g z).val)).symm
      intro p F _ _ _ φ J _ τ q r c ht
      obtain ⟨hfree,hval⟩ := hread φ (τ ∘ Subtype.val) (q ∘ Subtype.val)
        (r ∘ Subtype.val) (front (testLast k r) c) ht.2.2
      let f := firstRows198 r j hj'
      refine ⟨independent_reindex f _ _ hfree,fun u => ?_⟩
      have hw : (fun x => u * Erdos366.ManyBlocks.shifted (B.snoc w) 0 (e x).val) =
          fun x => u * Erdos366.ManyBlocks.shifted B 0 (g x).val := by
        funext x
        change u * Erdos366.ManyBlocks.shifted (B.snoc w) 0 (Fin.castAdd l (g x).val) = _
        rw [Erdos366.ManyBlocks.shifted, Fin.append_left]
      rw [pieceCost,ite_eq_right h,hval,hw]
      exact (Erdos366.Transport.signed_reindex f _ ((q ∘ Subtype.val) ∘ Subtype.val)
        (outside φ Q.val Q.property) _ hfree (fun x => u * Erdos366.ManyBlocks.shifted B 0 (g x).val)).symm

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.extract198
