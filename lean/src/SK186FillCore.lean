import SK139DepthReverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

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

open Module

/-- A square matrix with one more column. Only the final row is varied. -/
abbrev FillIndex186 (n : ℕ) := Fin n ⊕ Unit

variable (R : Matrix (Fin N) (Fin N) (𝓞 E))
  (u : Matrix (Fin N) Unit (𝓞 E))

def fillBase186 : Matrix (FillIndex186 N) (FillIndex186 N) (𝓞 E) :=
  Matrix.fromBlocks R u 0 1

def fillMat186 (w : FillIndex186 N → 𝓞 E) :=
  (fillBase186 R u).updateRow (.inr ()) w

omit [NumberField E] in
theorem fillTop186 (w : FillIndex186 N → 𝓞 E) (i : Fin N) :
    fillMat186 R u w (.inl i) = appendCols R u i := by
  rw [fillMat186,Matrix.updateRow_ne (by simp)]
  funext j
  cases j <;> rfl

omit [NumberField E] in
theorem fillEnd186 (w : FillIndex186 N → 𝓞 E) :
    fillMat186 R u w (.inr ()) = w :=
  Matrix.updateRow_self

def fillLinear186 : (FillIndex186 N → 𝓞 E) →ₗ[𝓞 E] 𝓞 E where
  toFun w := (fillMat186 R u w).det
  map_add' _ _ := Matrix.det_updateRow_add _ _ _ _
  map_smul' a w := Matrix.det_updateRow_smul _ _ a w

omit [NumberField E] in
theorem fillBaseDet186 :
    fillLinear186 R u (fillBase186 R u (.inr ())) = R.det := by
  have he : fillMat186 R u (fillBase186 R u (.inr ())) = fillBase186 R u := by
    ext i j
    cases i with
    | inl i => rw [fillMat186, Matrix.updateRow_ne (by simp)]
    | inr i => cases i; rw [fillEnd186]
  change (fillMat186 R u _).det = _
  rw [he,fillBase186, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,mul_one]

/-- Extend independent residue rows by a single row. -/
theorem fillField186 {F : Type} [Field F] (a : Fin N → FillIndex186 N → F)
    (ha : LinearIndependent F a) :
    ∃ w : FillIndex186 N → F,
      LinearIndependent F (Sum.elim a (fun _ : Unit => w)) := by
  let V := Submodule.span F (Set.range a)
  have hlt : finrank F V < finrank F (FillIndex186 N → F) := by
    rw [finrank_span_eq_card ha, Module.finrank_pi]
    simp [FillIndex186]
  obtain ⟨w,hw⟩ : ∃ w, w ∉ V := by
    by_contra! h
    have he : V = ⊤ := eq_top_iff.mpr fun x _ => h x
    rw [he, finrank_top] at hlt
    exact hlt.false
  refine ⟨w,?_⟩
  rw [linearIndependent_sum,@Set.range_unique _ Unit,@linearIndependent_unique_iff Unit,
    Submodule.disjoint_span_singleton]
  have hn : w ≠ 0 := by rintro rfl; exact hw V.zero_mem
  exact ⟨ha,hn,fun h => (hw h).elim⟩

/-- For every prime at which the given rows are independent, one
value of the determinant functional is outside that prime. -/
theorem fillAvoid186 (v : FinPlace E) (hv : fullAt v (appendCols R u)) :
    ∃ w : FillIndex186 N → 𝓞 E, fillLinear186 R u w ∉ v.asIdeal := by
  let a := fun i j => residueMap v (appendCols R u i j)
  obtain ⟨b,hb⟩ := fillField186 a hv
  choose w hw using fun j => residue_onto v (b j)
  let L := (residueMap v).mapMatrix (fillMat186 R u w)
  have he : L.row = Sum.elim a (fun _ : Unit => b) := by
    funext i j
    change residueMap v (fillMat186 R u w i j) = _
    cases i with
    | inl i => rw [fillTop186]; rfl
    | inr i => cases i; rw [fillEnd186,hw]; rfl
  have hL : IsUnit L.det := by
    rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_rows_iff_isUnit,he]
    exact hb
  refine ⟨w,?_⟩
  rw [← Erdos366.BatchGate.kernel v, RingHom.mem_ker]
  change residueMap v (fillMat186 R u w).det ≠ 0
  rw [RingHom.map_det]
  exact hL.ne_zero

omit [NumberField E] in
theorem fillDet186 (q : Fin N → ℕ)
    (ht : ∀ i j, i < j → R i j = 0) (hd : ∀ i, R i i = (q i : 𝓞 E)) :
    R.det = ∏ i, (q i : 𝓞 E) := by
  rw [Matrix.det_of_isLowerTriangular R (fun i j hij => ht i j hij)]
  exact Finset.prod_congr rfl fun i _ => hd i

/-- The image ideal contains the diagonal product. A maximal ideal
containing it would be over a prescribed prime, where full rank
provides a determinant outside that ideal. No principal ideal or
squarefreeness assumption is required. -/
theorem fillRaw186 (q : Fin N → ℕ) (hq : ∀ i, (q i).Prime)
    (ht : ∀ i j, i < j → R i j = 0) (hd : ∀ i, R i i = (q i : 𝓞 E))
    (hfull : ∀ j, ∀ v : PPlace E (q j), fullAt v.val (appendCols R u)) :
    ∃ w : FillIndex186 N → 𝓞 E, fillLinear186 R u w = 1 := by
  let I : Ideal (𝓞 E) := LinearMap.range (fillLinear186 R u)
  suffices he : I = ⊤ from show (1 : 𝓞 E) ∈ I by rw [he]; trivial
  by_contra h
  obtain ⟨P,hP,hIP⟩ := Ideal.exists_le_maximal I h
  have hm : R.det ∈ P := hIP (show R.det ∈ I from ⟨_,fillBaseDet186 R u⟩)
  rw [fillDet186 R q ht hd] at hm
  have : P.IsPrime := hP.isPrime
  obtain ⟨j,_,hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
  have hn : P ≠ ⊥ := by
    rintro rfl
    exact (Nat.cast_ne_zero.mpr (hq j).ne_zero) (Ideal.mem_bot.mp hj)
  let v : FinPlace E := ⟨P,hP.isPrime,hn⟩
  have hv : v.resPrime.val = q j := (v.prime_mem_iff _ (hq j)).mp hj
  obtain ⟨w,hw⟩ := fillAvoid186 R u v (hfull j ⟨v,hv⟩)
  exact hw (hIP (show fillLinear186 R u w ∈ I from ⟨w,rfl⟩))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.FillIndex186
#print axioms Erdos366.Skeleton.Neutral.fillBase186
#print axioms Erdos366.Skeleton.Neutral.fillMat186
#print axioms Erdos366.Skeleton.Neutral.fillTop186
#print axioms Erdos366.Skeleton.Neutral.fillEnd186
#print axioms Erdos366.Skeleton.Neutral.fillLinear186
#print axioms Erdos366.Skeleton.Neutral.fillBaseDet186
#print axioms Erdos366.Skeleton.Neutral.fillField186
#print axioms Erdos366.Skeleton.Neutral.fillAvoid186
#print axioms Erdos366.Skeleton.Neutral.fillDet186
#print axioms Erdos366.Skeleton.Neutral.fillRaw186
