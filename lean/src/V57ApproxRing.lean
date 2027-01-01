import V57Ring
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.ContinuousMap.Compact

namespace Erdos366.Phase
noncomputable section
set_option autoImplicit false

variable {ι R : Type} [CommRing R] (D : Set (ι → ℂ)) (σ : R →+* ℂ)

/-- Evaluating polynomials on the whole domain, as continuous functions. -/
def evalOnDomain : MvPolynomial ι R →+* C(↥D,ℂ) :=
  MvPolynomial.eval₂Hom (ContinuousMap.C.comp σ)
    (fun i => ⟨fun z : D => z.val i, (continuous_apply i).comp continuous_subtype_val⟩)

theorem evalOnDomain_apply (P : MvPolynomial ι R) (x : D) :
    evalOnDomain D σ P x = MvPolynomial.eval₂ σ x.val P := by
  let ev := (ContinuousMap.evalAlgHom ℂ ℂ x).toRingHom
  change (ev.comp (evalOnDomain D σ)) P = _
  rw [evalOnDomain,MvPolynomial.comp_eval₂Hom]
  rfl

variable [CompactSpace (↥D)]

theorem evalOnDomain_constants (hd : DenseRange σ) (z : ℂ) :
    ContinuousMap.const (↥D) z ∈ (evalOnDomain D σ).range.topologicalClosure := by
  have hi : ContinuousMap.const (↥D) '' Set.range σ ⊆
      ((evalOnDomain D σ).range : Set C(↥D,ℂ)) := by
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    refine RingHom.mem_range.mpr ⟨MvPolynomial.C a,?_⟩
    rw [evalOnDomain,MvPolynomial.eval₂Hom_C]
    rfl
  exact closure_mono hi (image_closure_subset_closure_image ContinuousMap.continuous_const'
    ⟨z,hd z,rfl⟩)

/-- If the coefficients are dense, the closed ring of polynomial functions
contains every complex constant. -/
def polyRing (hd : DenseRange σ) : ClosedRing (↥D) where
  sub := (evalOnDomain D σ).range.topologicalClosure
  closed := (evalOnDomain D σ).range.isClosed_topologicalClosure
  constants := evalOnDomain_constants D σ hd

theorem ap_coordinate (hd : DenseRange σ) (i : ι) :
    Ap (polyRing D σ hd) (fun z : D => z.val i) := by
  refine ⟨evalOnDomain D σ (MvPolynomial.X i),?_,fun z => ?_⟩
  · exact (evalOnDomain D σ).range.le_topologicalClosure (RingHom.mem_range.mpr ⟨_,rfl⟩)
  rw [evalOnDomain,MvPolynomial.eval₂Hom_X']
  rfl

end
end Erdos366.Phase
