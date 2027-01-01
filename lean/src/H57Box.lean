import H57Degree
import H57Estimate
namespace Erdos366.Hermite
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n]

open Matrix
variable {R F : Type} [CommRing R] [CommRing F]

def multi (D : ℕ) (h : n → Fin (D+1)) : n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (h i).val

omit [DecidableEq n] in
theorem multi_inj (D : ℕ) : Function.Injective (multi (n := n) D) := by
  intro a b he
  funext i
  exact Fin.ext (congrArg (fun t : n →₀ ℕ => t i) he)

/-- One coefficient row over R works at all points, even outside R. -/
theorem box_eval (P : MvPolynomial n R) (D : ℕ) (hd : P.totalDegree ≤ D)
    (f : R →+* F) (x : n → F) :
    eval₂ f x P = ∑ h : n → Fin (D+1), f (P.coeff (multi D h)) * ∏ i, x i ^ (h i).val := by
  have hs : P.support ⊆ Finset.univ.image (multi (n := n) D) := by
    intro k hk
    have h (i : n) := (monomial_le_degreeOf i hk).trans ((degreeOf_le_totalDegree P i).trans hd)
    exact Finset.mem_image.mpr ⟨fun i => ⟨k i, Nat.lt_succ_of_le (h i)⟩,
      Finset.mem_univ _, Finsupp.ext (fun _ => rfl)⟩
  rw [eval₂_eq', Finset.sum_subset hs, Finset.sum_image (multi_inj D).injOn]
  · rfl
  intro k _ hk
  rw [MvPolynomial.notMem_support_iff.mp hk,map_zero,zero_mul]
end
end Erdos366.Hermite
