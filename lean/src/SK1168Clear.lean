import SK1167End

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


open MvPolynomial Finset Gauss
set_option maxHeartbeats 1000000
set_option maxRecDepth 30000

/-- Spectral 4879–4880. One positive integer clears the coefficients of
all assignments simultaneously, without assuming the variable set finite. -/
theorem clear1168 {A ν X : Type} [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A]
    [Finite X] (P : X → MvPolynomial ν A) :
    ∃ d : ℕ, 0 < d ∧ ∀ x, MvPolynomial.C (d:A) * P x ∈ Gauss.intPoly ν A := by
  let := Fintype.ofFinite X
  let : Algebra.IsAlgebraic ℤ A :=
    ⟨fun a => (IsFractionRing.isAlgebraic_iff ℤ ℚ A).mpr
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a)⟩
  let c := fun x => (P x).support.image (P x).coeff
  obtain ⟨r,hr,h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (univ.biUnion c)
  refine ⟨r.natAbs,Int.natAbs_pos.mpr hr,fun x => ?_⟩
  rw [(P x).as_sum,Finset.mul_sum]
  refine (intPoly ν A).sum_mem fun k hk => ?_
  have hi := h ((P x).coeff k)
    (mem_biUnion.mpr ⟨x,mem_univ x,Finset.mem_image_of_mem _ hk⟩)
  rw [zsmul_eq_mul] at hi
  have hp : IsIntegral ℤ ((r.natAbs : A) * (P x).coeff k) := by
    rcases Int.natAbs_eq r with he | he
    · rw [he,Int.cast_natCast] at hi
      exact hi
    · rw [he,Int.cast_neg,Int.cast_natCast,neg_mul] at hi
      simpa only [neg_neg] using hi.neg
  rw [MvPolynomial.monomial_eq,← mul_assoc,← map_mul]
  refine (intPoly ν A).mul_mem (intPoly_C hp) ?_
  exact (intPoly ν A).prod_mem fun i _ => (intPoly ν A).pow_mem (intPoly_X i) _


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.clear1168
