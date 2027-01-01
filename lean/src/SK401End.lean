import SK401Clear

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

theorem clear401 [Fintype I] (U : Finset ν)
    (p : I → MvPolynomial (ν ⊕ ↥U) F) :
    ∃ (m : ℕ) (d : ℤ) (q : I → MvPolynomial ν F), d ≠ 0 ∧
      (∀ i, q i ∈ intPoly ν F) ∧
      ∀ (i : I) (B : Type) [Field B] (σ : F →+* B) (z : ν → B),
        (∀ j ∈ U, z j ≠ 0) →
        MvPolynomial.eval₂Hom σ z (q i) = ((d:B)*(∏ j ∈ U, z j)^m) *
          MvPolynomial.eval₂Hom σ (Sum.elim z (fun j : ↥U => (z j)⁻¹)) (p i) := by
  obtain ⟨m,hm⟩ := family300 U p
  obtain ⟨r,hr⟩ := hm m le_rfl
  obtain ⟨d,hd,hi⟩ := uniform401 r
  refine ⟨m,d,fun i => MvPolynomial.C (d:F) * r i,hd,hi,?_⟩
  intro i B _ σ z hz
  rw [map_mul,MvPolynomial.eval₂Hom_C,map_intCast,hr i B σ z hz,mul_assoc]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.clear401
