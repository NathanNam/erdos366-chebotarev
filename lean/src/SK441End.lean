import SK416End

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


open Gauss Finset
variable {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
set_option maxHeartbeats 6600000

theorem clear441 (A : Finset F) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ a ∈ A, IsIntegral ℤ ((d : F)*a) := by
  choose m hm hi using fun a : F => Gauss.denominator a
  refine ⟨∏ a ∈ A, m a, prod_ne_zero_iff.mpr (fun a _ => hm a), ?_⟩
  intro a ha
  obtain ⟨b,hb⟩ := dvd_prod_of_mem m ha
  rw [hb,Int.cast_mul,mul_comm (m a : F),mul_assoc]
  exact (isIntegral_intCast b).mul (hi a)

theorem family441 (A : Finset F) :
    ∃ d : F, d ≠ 0 ∧ ∀ (a : F), a ∈ A → ∀ {μ : Type} (U : Finset μ)
      (q : MvPolynomial (↥(unitSet302 U) ⊕ ↥(unitSet302 U)) F),
      q ∈ intPoly _ F → cleared416 U d (MvPolynomial.C a * MvPolynomial.rename (corner400 U) q) := by
  obtain ⟨m,hm,h⟩ := clear441 A
  have hm' : (m : F) ≠ 0 := Int.cast_ne_zero.mpr hm
  refine ⟨(m:F)⁻¹,inv_ne_zero hm',?_⟩
  intro a ha μ U q hq
  refine ⟨MvPolynomial.C ((m:F)*a)*q, mul_mem (intPoly_C (h a ha)) hq,?_⟩
  rw [map_mul,MvPolynomial.rename_C,← mul_assoc,← map_mul,inv_mul_cancel_left₀ hm']

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem affine441 {μ : Type} (U : Finset μ) {d a : F}
    (h : ∀ q : MvPolynomial (↥(unitSet302 U) ⊕ ↥(unitSet302 U)) F,
      q ∈ intPoly _ F → cleared416 U d (MvPolynomial.C a * MvPolynomial.rename (corner400 U) q))
    {r s : F} (hr : IsIntegral ℤ r) (hs : IsIntegral ℤ s) (l : ↥(unitSet302 U)) :
    cleared416 U d (MvPolynomial.C a *
      (MvPolynomial.C r + MvPolynomial.C s * MvPolynomial.X (.inr l))) := by
  have hq := h _ (add_mem (intPoly_C hr) (mul_mem (intPoly_C hs) (intPoly_X (.inr l))))
  rw [map_add, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_C,
    MvPolynomial.rename_X] at hq
  exact hq

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.clear441
#print axioms Erdos366.Skeleton.Neutral.family441
#print axioms Erdos366.Skeleton.Neutral.affine441
