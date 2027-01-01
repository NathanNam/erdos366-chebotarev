import SK300Universal
import OAI.NumberTheory.Beal.Gauss.Box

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
variable {ν F I : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
set_option maxHeartbeats 4200000

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem integer401 (d : ℤ) :
    (MvPolynomial.C (d : F) : MvPolynomial ν F) ∈ intPoly ν F := by
  exact intPoly_C (isIntegral_intCast d)

theorem denominator401 (p : MvPolynomial ν F) :
    ∃ d : ℤ, d ≠ 0 ∧ MvPolynomial.C (d : F) * p ∈ intPoly ν F := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨d,hd,hi⟩ := Gauss.denominator a
    exact ⟨d,hd,by rw [← map_mul]; exact intPoly_C hi⟩
  | add p q hp hq =>
    obtain ⟨a,ha,hp⟩ := hp
    obtain ⟨b,hb,hq⟩ := hq
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    have he : MvPolynomial.C ((↑(a*b):F)) * (p+q) =
        MvPolynomial.C (b:F) * (MvPolynomial.C (a:F)*p) +
        MvPolynomial.C (a:F) * (MvPolynomial.C (b:F)*q) := by
      rw [Int.cast_mul,map_mul]
      ring
    rw [he]
    exact add_mem (mul_mem (integer401 b) hp) (mul_mem (integer401 a) hq)
  | mul_X p i hp =>
    obtain ⟨a,ha,hp⟩ := hp
    exact ⟨a,ha,by rw [← mul_assoc]; exact mul_mem hp (intPoly_X i)⟩

theorem uniform401 [Fintype I] (p : I → MvPolynomial ν F) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ i, MvPolynomial.C (d : F) * p i ∈ intPoly ν F := by
  choose a ha hi using fun i => denominator401 (p i)
  refine ⟨∏ i, a i,prod_ne_zero_iff.mpr (fun i _ => ha i),?_⟩
  intro i
  obtain ⟨m,he⟩ := dvd_prod_of_mem a (mem_univ i)
  rw [he,Int.cast_mul,map_mul,mul_comm (MvPolynomial.C (a i:F)),mul_assoc]
  exact mul_mem (integer401 m) (hi i)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.integer401
#print axioms Erdos366.Skeleton.Neutral.denominator401
#print axioms Erdos366.Skeleton.Neutral.uniform401
