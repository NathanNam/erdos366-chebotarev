import I25Frac
import Mathlib.Algebra.MvPolynomial.Variables

namespace Erdos366.Prices.Interp
open Filter
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {A J ν : Type} [Field A]

/-- Forget every variable outside the finite subfamily by setting it to zero. -/
def project (s : Finset J) : MvPolynomial J A →+* MvPolynomial (↥s) A :=
  (MvPolynomial.killCompl (f := (Subtype.val : ↥s → J)) Subtype.val_injective).toRingHom

theorem project_rename (f : ν ↪ J) (s : Finset J) (h : ∀ j, f j ∈ s)
    (T : MvPolynomial ν A) :
    project s (MvPolynomial.rename f T) =
      MvPolynomial.rename (fun j => (⟨f j,h j⟩ : ↥s)) T := by
  let g : ν → ↥s := fun j => ⟨f j,h j⟩
  have eq : MvPolynomial.rename (Subtype.val : ↥s → J) (MvPolynomial.rename g T) =
      MvPolynomial.rename f T := MvPolynomial.rename_rename g _ T
  rw [← eq]
  exact MvPolynomial.killCompl_rename_app Subtype.val_injective _

theorem finite_presentation {X : Type} [Finite X] (P : X → MvPolynomial J A) :
    ∃ s : Finset J, ∃ T : X → MvPolynomial (↥s) A,
      P = MvPolynomial.rename (Subtype.val : ↥s → J) ∘ T := by
  let := Fintype.ofFinite X
  let s := Finset.univ.biUnion (fun x => (P x).vars)
  have hs (x : X) : ↑(P x).vars ⊆ Set.range (Subtype.val : ↥s → J) := by
    intro j hj
    exact ⟨⟨j, Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,hj⟩⟩,rfl⟩
  choose T hT using fun x =>
    MvPolynomial.exists_rename_eq_of_vars_subset_range (P x) _ Subtype.val_injective (hs x)
  exact ⟨s,T,(funext hT).symm⟩

/-- Each fixed nonzero denominator survives all sufficiently large projections. -/
theorem project_ne (P : MvPolynomial J A) (hn : P ≠ 0) :
    ∀ᶠ s : Finset J in atTop, project s P ≠ 0 := by
  filter_upwards [eventually_ge_atTop P.vars] with s hs
  have hv : ↑P.vars ⊆ Set.range (Subtype.val : ↥s → J) :=
    fun j hj => ⟨⟨j,hs hj⟩,rfl⟩
  obtain ⟨T,hT⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P _
    Subtype.val_injective hv
  have he : project s P = T := by
    rw [← hT]
    exact MvPolynomial.killCompl_rename_app Subtype.val_injective T
  rw [he]
  exact fun h => hn (hT.symm.trans (by rw [h,map_zero]))

end
end Erdos366.Prices.Interp
