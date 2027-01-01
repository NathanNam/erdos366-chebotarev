import SK1425End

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

theorem factor1426 (hl : LinearIndependent ℂ A.col) (x : ι → ℝ)
    (hx : Function.Injective x) :
    ∃ B : Matrix ι ι ℂ, (∀ i j, B i j ≠ 0 → x j ≤ x i) ∧
      (∀ i, 0 < (B i i).re ∧ (B i i).im = 0) ∧ Bᴴ * B = Aᴴ * A := by
  let : LinearOrder ι := LinearOrder.lift' (fun i => -x i)
    (fun _ _ h => hx (neg_injective h))
  let e := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm
  obtain ⟨B,hb,hd,h⟩ := ordered1425 (fun i => e (A.col i))
    (hl.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective))
  refine ⟨B,?_,hd,?_⟩
  · intro i j he
    by_contra! hn
    exact he (hb i j (show -x j < -x i from neg_lt_neg hn))
  · ext i j : 1
    rw [h,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,dotProduct,Pi.star_apply]
    exact sum_congr rfl fun k _ => mul_comm _ _

theorem suffix1426 (s : Finset ι)
    (h : ∀ i j, j ∈ s → A i j ≠ 0 → i ∈ s) :
    (Aᴴ * A).submatrix (Subtype.val : (↥s) → ι) (Subtype.val : (↥s) → ι) =
      (A.submatrix (Subtype.val : (↥s) → ι) (Subtype.val : (↥s) → ι))ᴴ *
        (A.submatrix (Subtype.val : (↥s) → ι) (Subtype.val : (↥s) → ι)) := by
  ext i j : 1
  simp only [Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [← Finset.sum_subtype s (fun z => Iff.rfl) (fun k => star (A k i.val) * A k j.val)]
  refine (sum_subset (subset_univ _) ?_).symm
  intro k _ hk
  rw [show A k j.val = 0 from by_contra fun hn => hk (h _ _ j.property hn),mul_zero]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.factor1426
#print axioms Erdos366.Skeleton.Neutral.suffix1426
