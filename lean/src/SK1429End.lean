import SK1428End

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

theorem weighted1429 (u : ι → ℝ) (p : ℝ → ℝ) (f l : ι → ℝ)
    (h : ∀ z : ℝ, (∑ i with u i = z, f i) = ∑ i with u i = z, l i) :
    (∑ i, p (u i) * f i) = ∑ i, p (u i) * l i := by
  have he (a : ι → ℝ) : (∑ i, p (u i) * a i) =
      ∑ z ∈ univ.image u, p z * (∑ i with u i = z, a i) := by
    rw [← sum_fiberwise_of_maps_to (show ∀ i ∈ (univ : Finset ι), u i ∈ univ.image u
        from fun i hi => mem_image_of_mem u hi) (fun i => p (u i) * a i)]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  simp only [he f,he l,h]

theorem replace1429 (x y u : ι → ℝ)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (ha : ∀ i j, A i j ≠ 0 → x j ≤ x i)
    (da : ∀ i, 0 < (A i i).re ∧ (A i i).im = 0)
    (fx : ∀ i j, u i < u j → x i < x j)
    (fy : ∀ i j, u i < u j → y i < y j) :
    ∃ B : Matrix ι ι ℂ, (∀ i j, B i j ≠ 0 → y j ≤ y i) ∧
      (∀ i, 0 < (B i i).re ∧ (B i i).im = 0) ∧ Bᴴ * B = Aᴴ * A ∧
      ∀ p : ℝ → ℝ, (∑ i, p (u i) * Real.log (B i i).re) =
        ∑ i, p (u i) * Real.log (A i i).re := by
  have hs : A.det ≠ 0 := by
    rw [det1427 A x hx ha]
    refine prod_ne_zero_iff.mpr fun i _ hh => ?_
    exact (da i).1.ne' (by rw [hh];rfl)
  obtain ⟨B,hb,db,he⟩ := factor1426 A (Matrix.linearIndependent_cols_of_det_ne_zero hs) y hy
  exact ⟨B,hb,db,he,fun p => weighted1429 u p _ _
    (equal1428 B A y x hy hx hb ha db da he u fy fx)⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.weighted1429
#print axioms Erdos366.Skeleton.Neutral.replace1429
