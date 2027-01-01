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


open Finset Matrix

theorem tensorBij1498 {K I B R : Type} [Fintype K] [Fintype I] [Fintype B] [CommRing R]
    (w : B ≃ (K → I)) (A : K → Matrix I I R) (ha : ∀ i, Function.Bijective (A i).mulVec) :
    Function.Bijective (Matrix.of (fun i j : B => ∏ k, A k (w i k) (w j k))).mulVec := by
  choose t ht using fun k : K => fun j : I =>
    (ha k).surjective (fun i => if i = j then (1 : R) else 0)
  have hentry (k : K) (i j : I) : (∑ n : I, A k i n * t k j n) = if i = j then 1 else 0 :=
    congrFun (ht k j) i
  let M : Matrix B B R := Matrix.of fun i j => ∏ k, A k (w i k) (w j k)
  let N : Matrix B B R := Matrix.of fun i j => ∏ k, t k (w j k) (w i k)
  have hinv : M * N = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    let f : K → I → R := fun k l => A k (w i k) l * t k (w j k) l
    have hm : (∑ l, M i l * N l j) = ∑ h : K → I, ∏ k, f k (h k) := by
      rw [← w.sum_comp (fun h => ∏ k, f k (h k))]
      exact sum_congr rfl fun l _ => (prod_mul_distrib ..).symm
    rw [hm, ← Fintype.prod_sum (κ := fun _ : K => I) f]
    simp only [f,hentry]
    by_cases h : i = j
    · subst j
      simp
    rw [ite_eq_right h]
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (w.injective.ne h)
    exact prod_eq_zero (mem_univ k) (ite_eq_right hk)
  have hinv' : N * M = 1 := mul_eq_one_comm.mp hinv
  have left : Function.LeftInverse N.mulVec M.mulVec := by
    intro v
    rw [Matrix.mulVec_mulVec, hinv', Matrix.one_mulVec]
  have right : Function.RightInverse N.mulVec M.mulVec := by
    intro v
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  exact ⟨left.injective,right.surjective⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tensorBij1498
