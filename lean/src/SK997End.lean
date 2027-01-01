import SK996End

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


open Finset Real
variable (P : Finset Nat.Primes) (b : ℝ)
set_option maxHeartbeats 6900000
set_option maxRecDepth 35000

variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A]

theorem torsion997 (z : letters996 P b) : IsOfFinOrder (symbol996 P b A z) := by
  unfold symbol996
  exact Finset.prod_induction _ IsOfFinOrder (fun _ _ => IsOfFinOrder.mul)
    (by simp) (fun _ _ => Seed.slot_finOrder A _)

theorem units997 (z : letters996 P b) :
    IsIntegral ℤ (symbol996 P b A z) ∧ IsIntegral ℤ ((symbol996 P b A z)⁻¹) ∧
      symbol996 P b A z ≠ 0 := by
  obtain ⟨n,hn,e⟩ := (torsion997 P b A z).exists_pow_eq_one
  refine ⟨IsIntegral.of_pow hn (by rw [e]; exact isIntegral_one),
    IsIntegral.of_pow hn (by rw [inv_pow,e,inv_one]; exact isIntegral_one),?_⟩
  intro h
  rw [h,zero_pow hn.ne'] at e
  exact zero_ne_one e

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) (σ : A →+* L.B)

def label997 (inv : Bool) (z : letters996 P b) :=
  σ (if inv then (symbol996 P b A z)⁻¹ else symbol996 P b A z)

theorem ring997 (m : L.I) (inv : Bool) (z : letters996 P b) :
    label997 P b A L σ inv z ∈ (L.lab m).O := by
  have h : IsIntegral ℤ (if inv then (symbol996 P b A z)⁻¹ else symbol996 P b A z) := by
    split
    · exact (units997 P b A z).2.1
    exact (units997 P b A z).1
  exact (L.lab m).mem_O_of_isIntegral (h.map σ.toIntAlgHom)

theorem inverse997 (z : letters996 P b) :
    label997 P b A L σ true z * label997 P b A L σ false z = 1 := by
  simp only [label997,ite_true,Bool.false_eq_true,ite_false,← map_mul,
    inv_mul_cancel₀ (units997 P b A z).2.2,map_one]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.torsion997
#print axioms Erdos366.Skeleton.Neutral.units997
#print axioms Erdos366.Skeleton.Neutral.label997
#print axioms Erdos366.Skeleton.Neutral.ring997
#print axioms Erdos366.Skeleton.Neutral.inverse997
