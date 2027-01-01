import SK1427End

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


open InnerProductSpace Module Matrix Finset
open scoped ComplexConjugate Matrix
set_option maxHeartbeats 2800000
variable {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ)

variable (B : Matrix ι ι ℂ) (x y : ι → ℝ)
  (hx : Function.Injective x) (hy : Function.Injective y)
  (ha : ∀ i j, A i j ≠ 0 → x j ≤ x i)
  (hb : ∀ i j, B i j ≠ 0 → y j ≤ y i)
  (da : ∀ i, 0 < (A i i).re ∧ (A i i).im = 0)
  (db : ∀ i, 0 < (B i i).re ∧ (B i i).im = 0)
  (hg : Aᴴ * A = Bᴴ * B)
include hx hy ha hb da db hg

theorem same1428 (s : Finset ι)
    (h₁ : ∀ i j, j ∈ s → x j ≤ x i → i ∈ s)
    (h₂ : ∀ i j, j ∈ s → y j ≤ y i → i ∈ s) :
    ∑ i ∈ s, Real.log (A i i).re = ∑ i ∈ s, Real.log (B i i).re := by
  let e : ↥s → ι := Subtype.val
  have he : (A.submatrix e e)ᴴ * A.submatrix e e = (B.submatrix e e)ᴴ * B.submatrix e e := by
    rw [← suffix1426 A s (fun i j h u => h₁ i j h (ha i j u)),hg]
    exact suffix1426 B s (fun i j h u => h₂ i j h (hb i j u))
  have p := volume1427 (A.submatrix e e) (x ∘ e) (hx.comp Subtype.val_injective)
    (fun i j => ha (e i) (e j)) (fun i => da (e i))
  have q := volume1427 (B.submatrix e e) (y ∘ e) (hy.comp Subtype.val_injective)
    (fun i j => hb (e i) (e j)) (fun i => db (e i))
  rw [he,q] at p
  rw [sum_subtype s (fun i => Iff.rfl),sum_subtype s (fun i => Iff.rfl)]
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) p.symm

variable (u : ι → ℝ) (fx : ∀ i j, u i < u j → x i < x j)
    (fy : ∀ i j, u i < u j → y i < y j)
include fx fy

theorem equal1428 (z : ℝ) :
    (∑ i with u i = z, Real.log (A i i).re) =
      ∑ i with u i = z, Real.log (B i i).re := by
  have hu (i j : ι) (h : x j ≤ x i) : u j ≤ u i :=
    le_of_not_gt fun h' => (not_lt_of_ge h) (fx i j h')
  have hv (i j : ι) (h : y j ≤ y i) : u j ≤ u i :=
    le_of_not_gt fun h' => (not_lt_of_ge h) (fy i j h')
  have hs := same1428 A B x y hx hy ha hb da db hg
  have hw := hs (univ.filter fun i => z ≤ u i)
    (by simp only [mem_filter,mem_univ,true_and];exact fun i j e h => e.trans (hu i j h))
    (by simp only [mem_filter,mem_univ,true_and];exact fun i j e h => e.trans (hv i j h))
  have ht := hs (univ.filter fun i => z < u i)
    (by simp only [mem_filter,mem_univ,true_and];exact fun i j e h => e.trans_le (hu i j h))
    (by simp only [mem_filter,mem_univ,true_and];exact fun i j e h => e.trans_le (hv i j h))
  have he (f : ι → ℝ) : (∑ i with z ≤ u i, f i) =
      (∑ i with z < u i, f i) + ∑ i with u i = z, f i := by
    rw [← sum_union (show Disjoint (univ.filter fun i => z < u i)
        (univ.filter fun i => u i = z) from disjoint_left.mpr fun i a b =>
        (mem_filter.mp a).2.ne (mem_filter.mp b).2.symm)]
    exact sum_congr (by
      ext i
      simp only [mem_union,mem_filter,mem_univ,true_and]
      exact le_iff_lt_or_eq.trans (or_congr Iff.rfl eq_comm)) (fun _ _ => rfl)
  rw [he,he,ht] at hw
  exact add_left_cancel hw


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.same1428
#print axioms Erdos366.Skeleton.Neutral.equal1428
