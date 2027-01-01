import SK186FillCore

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith
open Erdos366.Skeleton.Depths Erdos366.BatchGate Erdos366.RingGate
open Global366 Global366.SlotEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8400

variable {E : Type} [Field E] [NumberField E] {N : ℕ}
  {A B : Type} [Fintype A] [Fintype B]

open Matrix

variable (M : Matrix (Fin N) A (𝓞 E)) (R : Matrix (Fin N) (Fin N) (𝓞 E))
  (U : Matrix (Fin N) B (𝓞 E)) (z : B) (w : FillIndex186 N → 𝓞 E)

omit [NumberField E]

/-- The extra columns other than z remain untouched as identity rows.
The special extra row uses the determinant-one completion on [R,u].
The leading rows are output in reverse order. -/
def fillBig186 : Matrix (Fin N ⊕ B) (A ⊕ B) (𝓞 E) :=
  Matrix.of (Sum.elim (fun i => appendCols (R * M) U (Fin.rev i))
    (fun j => if j=z then
      Sum.elim (fun a => ∑ i, w (.inl i) * M i a) (Pi.single z (w (.inr ())))
    else Sum.elim (fun _ => 0) (Pi.single j 1)))

def fillPack186 (x : A ⊕ B → 𝓞 E) : FillIndex186 N → 𝓞 E :=
  Sum.elim (M.mulVec (x ∘ Sum.inl)) (fun _ => x (.inr z))

def fillRest186 (i : Fin N) (x : B → 𝓞 E) :=
  U i ⬝ᵥ (Function.update x z 0)

def fillPart186 : Matrix (Fin N) Unit (𝓞 E) :=
  U.submatrix id (fun _ => z)

omit [Fintype A] [Fintype B] in
theorem fillBigTop186 (i : Fin N) :
    fillBig186 M R U z w (.inl (Fin.rev i)) = appendCols (R * M) U i := by
  change appendCols (R * M) U (Fin.rev (Fin.rev i)) = _
  rw [Fin.rev_rev]

theorem fillSplit186 (i : Fin N) (x : B → 𝓞 E) :
    U i ⬝ᵥ x = U i z * x z + fillRest186 U z i x := by
  have he : Pi.single z (x z) + Function.update x z 0 = x := by
    funext j
    by_cases hj : j = z
    · subst j; simp
    · simp [hj]
  rw [← dotProduct_single]
  symm
  exact (dotProduct_add _ _ _).symm.trans (congrArg (fun a => U i ⬝ᵥ a) he)

theorem fillRestCong186 (i : Fin N) (x y : B → 𝓞 E)
    (h : ∀ j, j ≠ z → x j = y j) :
    fillRest186 U z i x = fillRest186 U z i y := by
  unfold fillRest186
  congr 1
  funext j
  by_cases hj : j = z
  · subst j; simp
  · simp [hj,h j hj]

theorem fillLeadAction186 (i : Fin N) (x : A ⊕ B → 𝓞 E) :
    (fillBig186 M R U z w).mulVec x (.inl (Fin.rev i)) =
    (fillMat186 R (fillPart186 U z) w).mulVec (fillPack186 M z x) (.inl i) +
      fillRest186 U z i (x ∘ Sum.inr) := by
  change fillBig186 M R U z w (.inl (Fin.rev i)) ⬝ᵥ x =
    fillMat186 R (fillPart186 U z) w (.inl i) ⬝ᵥ fillPack186 M z x + _
  rw [fillBigTop186, fillTop186, Matrix.dotProduct_block,
    Matrix.dotProduct_block (appendCols R _ i)]
  change (R * M).mulVec (x ∘ Sum.inl) i + U i ⬝ᵥ (x ∘ Sum.inr) =
    (R.mulVec (M.mulVec (x ∘ Sum.inl)) i +
      (fillPart186 U z i ⬝ᵥ fun _ : Unit => x (.inr z))) + _
  rw [Matrix.mulVec_mulVec,fillSplit186 U z i,dotProduct_pUnit,add_assoc]
  rfl

theorem fillFinalAction186 (x : A ⊕ B → 𝓞 E) :
    (fillBig186 M R U z w).mulVec x (.inr z) =
    (fillMat186 R (fillPart186 U z) w).mulVec (fillPack186 M z x) (.inr ()) := by
  change fillBig186 M R U z w (.inr z) ⬝ᵥ x =
    fillMat186 R (fillPart186 U z) w (.inr ()) ⬝ᵥ fillPack186 M z x
  rw [fillEnd186,Matrix.dotProduct_block,Matrix.dotProduct_block w]
  simp only [fillBig186,Matrix.of_apply,Sum.elim_inr,↓reduceIte,Function.comp_def]
  change ((fun a => ∑ i, w (.inl i) * M i a) ⬝ᵥ (x ∘ Sum.inl)) +
    Pi.single z (w (.inr ())) ⬝ᵥ (x ∘ Sum.inr) = _
  rw [single_dotProduct,dotProduct_pUnit]
  exact congrArg (fun t => t + w (.inr ()) * x (.inr z))
    (dotProduct_assoc (w ∘ Sum.inl) (x ∘ Sum.inl) M)

theorem fillExtraAction186 (j : B) (hj : j ≠ z) (x : A ⊕ B → 𝓞 E) :
    (fillBig186 M R U z w).mulVec x (.inr j) = x (.inr j) := by
  unfold Matrix.mulVec
  rw [Matrix.dotProduct_block]
  simp only [fillBig186,Matrix.of_apply,Sum.elim_inr,hj,↓reduceIte]
  change (0 : A → 𝓞 E) ⬝ᵥ (x ∘ Sum.inl) +
    Pi.single j 1 ⬝ᵥ (x ∘ Sum.inr) = _
  rw [single_dotProduct,zero_dotProduct,zero_add,one_mul]
  rfl

def fillRhs186 (y : Fin N ⊕ B → 𝓞 E) : FillIndex186 N → 𝓞 E :=
  Sum.elim (fun i => y (.inl (Fin.rev i)) - fillRest186 U z i (y ∘ Sum.inr))
    (fun _ => y (.inr z))

/-- Solving with the enlarged matrix fixes the untouched coordinates
and requires just one square solve with the small completed matrix. -/
theorem fillTest186 (x : A ⊕ B → 𝓞 E) (y : Fin N ⊕ B → 𝓞 E) :
    (fillBig186 M R U z w).mulVec x = y ↔
      (∀ j, j ≠ z → x (.inr j) = y (.inr j)) ∧
      (fillMat186 R (fillPart186 U z) w).mulVec (fillPack186 M z x) =
        fillRhs186 U z y := by
  constructor
  · intro h
    have he : ∀ j, j ≠ z → x (.inr j) = y (.inr j) :=
      fun j hj => (fillExtraAction186 M R U z w j hj x).symm.trans (congrFun h _)
    refine ⟨he,?_⟩
    funext i
    cases i with
    | inl i =>
      apply eq_sub_of_add_eq
      rw [← fillRestCong186 U z i (x ∘ Sum.inr) (y ∘ Sum.inr) he,
        ← fillLeadAction186,h]
    | inr i => cases i; rw [← fillFinalAction186,h]; rfl
  · rintro ⟨he,hs⟩
    funext i
    cases i with
    | inl i =>
      conv_lhs => rw [← Fin.rev_rev i]
      rw [fillLeadAction186,hs,fillRestCong186 U z _ (x ∘ Sum.inr) (y ∘ Sum.inr) he]
      simp [fillRhs186]
    | inr j =>
      by_cases hj : j = z
      · subst j; rw [fillFinalAction186,hs]; rfl
      · exact (fillExtraAction186 M R U z w j hj x).trans (he j hj)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fillBig186
#print axioms Erdos366.Skeleton.Neutral.fillPack186
#print axioms Erdos366.Skeleton.Neutral.fillRest186
#print axioms Erdos366.Skeleton.Neutral.fillPart186
#print axioms Erdos366.Skeleton.Neutral.fillBigTop186
#print axioms Erdos366.Skeleton.Neutral.fillSplit186
#print axioms Erdos366.Skeleton.Neutral.fillRestCong186
#print axioms Erdos366.Skeleton.Neutral.fillLeadAction186
#print axioms Erdos366.Skeleton.Neutral.fillFinalAction186
#print axioms Erdos366.Skeleton.Neutral.fillExtraAction186
#print axioms Erdos366.Skeleton.Neutral.fillRhs186
#print axioms Erdos366.Skeleton.Neutral.fillTest186
