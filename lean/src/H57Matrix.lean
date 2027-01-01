import H57Box
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n]

open Matrix
variable {R : Type} [CommRing R] [Algebra ℚ R]
variable (b : ℕ) (y : n → MvPolynomial n R) (Z : Matrix n n R) (v : R)

/-- The n polynomial variables here are sensor inputs, separate from V and D. -/
def rowPolynomial (j : n → Fin (b^2)) : MvPolynomial n R :=
  C (v^b) * hermiteR b y (Z.map C) (indexOf b j)

omit [DecidableEq n] in
theorem row_degree (hy : ∀ i, (y i).totalDegree ≤ 1) (j : n → Fin (b^2)) :
    (rowPolynomial b y Z v j).totalDegree ≤ Fintype.card n * (b^2 - 1) := by
  have hz : ∀ i j, ((Z.map (C : R →+* MvPolynomial n R)) i j).totalDegree ≤ 0 :=
    fun _ _ => (totalDegree_C _).le
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (hermiteR_degree b y _ hy hz _).trans
  rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => Nat.le_sub_one_of_lt (j i).isLt

/-- One matrix over the supplied coefficient ring, before choosing an
extension or the sensor values. The exponents include both endpoints. -/
theorem one_matrix (hy : ∀ i, (y i).totalDegree ≤ 1) :
    ∃ A : Matrix (n → Fin (b^2)) (n → Fin (Fintype.card n * (b^2 - 1) + 1)) R,
      ∀ {F : Type} [CommRing F] [Algebra ℚ F] (f : R →+* F) (x : n → F),
        (A.map f) *ᵥ (fun h => ∏ i, x i ^ (h i).val) =
        fun j => (f v)^b * hermiteR b (fun i => eval₂ f x (y i)) (Z.map f) (indexOf b j) := by
  let D := Fintype.card n * (b^2 - 1)
  refine ⟨fun j h => (rowPolynomial b y Z v j).coeff (multi D h),?_⟩
  intro F _ _ f x
  funext j
  have he := box_eval (rowPolynomial b y Z v j) D (row_degree b y Z v hy j) f x
  refine he.symm.trans ?_
  rw [rowPolynomial, eval₂_mul,eval₂_C,map_pow]
  have hz : (Z.map C).map (eval₂Hom f x) = Z.map f := Matrix.ext fun i j => eval₂_C f x _
  rw [← coe_eval₂Hom,hermiteR_map,hz]
  rfl

end
end Erdos366.Hermite
