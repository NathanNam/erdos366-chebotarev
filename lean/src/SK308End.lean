import SK305End
import MarkOrbitSize
import MarkPartner
import EnergyArchConj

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


open Global366.Mark24 Read366
open scoped ComplexConjugate
variable {A : ℤ} {Z u : E}

omit [IsGalois ℚ E] in
theorem recover308 (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) (f g : Gal(E/ℚ))
    (h : f ((1-u)/(Z-Z^2*u)) = g ((1-u)/(Z-Z^2*u))) :
    f u = g u := by
  refine (ratio_unique hA (Z:=f Z) (W:=g Z) ?_ ?_ ?_ ?_ ?_).2
  · simpa using congrArg f hz
  · simpa using congrArg g hz
  · simpa [FullPoly,map_ofNat] using congrArg f hu
  · simpa [FullPoly,map_ofNat] using congrArg g hu
  · simpa using h

/-- Every choice of complex conjugation fails to commute on the mark
with at least one automorphism, also in any finite Galois enlargement. -/
theorem conjugate308 (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) (τ : E →+* ℂ) :
    ∃ r : Gal(E/ℚ), r (conjugator τ ((1-u)/(Z-Z^2*u))) ≠
      conjugator τ (r ((1-u)/(Z-Z^2*u))) := by
  by_contra! h
  apply no_conjugate hA hu (conjugator τ u)
  intro σ
  let r := (labelEmbedding τ).symm σ.toRingHom
  have he (z : E) : τ (r z) = σ z :=
    RingHom.congr_fun ((labelEmbedding τ).apply_symm_apply σ.toRingHom) z
  have heq : r (conjugator τ u) = conjugator τ (r u) :=
    recover308 hA hz hu (r * conjugator τ) (conjugator τ * r) (h r)
  rw [← he,← he,heq,conjugator_spec,ComplexEmbedding.conjugate_coe_eq]

theorem noncommute308 (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) :
    ∃ f g : Gal(E/ℚ), f (g ((1-u)/(Z-Z^2*u))) ≠ g (f ((1-u)/(Z-Z^2*u))) := by
  let τ : E →+* ℂ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨r,hr⟩ := conjugate308 hA hz hu τ
  exact ⟨r,conjugator τ,hr⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.recover308
#print axioms Erdos366.Skeleton.Neutral.conjugate308
#print axioms Erdos366.Skeleton.Neutral.noncommute308
