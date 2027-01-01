import DegreeNorm
import CoverStepFibres
import MarkSeparate

/-! Recovering the oriented pair from its ratio over any number field,
then counting at least eight different Galois images by the octic. -/
namespace Global366.Mark24
open Polynomial Read366 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {A : ℤ} {E : Type} [Field E] [NumberField E] {Z W u v : E}

theorem mark_den (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) : Z-Z^2*u ≠ 0 := by
  have hc : Z^3 = 1 := by linear_combination (Z-1)*hz
  intro h
  have hzu : u=Z^2 := by linear_combination -Z*h - u*hc
  have hu6 : u^6=1 := by rw [hzu, ← pow_mul, show 2*6 = 3*4 by decide, pow_mul, hc, one_pow]
  have hu18 : u^18=1 := by rw [show 18=6*3 by decide, pow_mul, hu6, one_pow]
  have hne : (A:E) ≠ 0 := by exact_mod_cast (show A ≠ 0 by linarith)
  simp [FullPoly,hu6,hu18,hne] at hu

theorem ratio_unique (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0) (hw : W^2+W+1=0)
    (hu : FullPoly (A:E) u=0) (hv : FullPoly (A:E) v=0)
    (he : (1-u)/(Z-Z^2*u)=(1-v)/(W-W^2*v)) : Z=W ∧ u=v := by
  let e : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have h : e Z = e W ∧ e u = e v := by
    refine injective_mark (A:=A) (by omega) ?_ ?_ ?_ ?_ ?_
    · simpa using congrArg e hz
    · simpa using congrArg e hw
    · simpa [FullPoly,map_ofNat] using congrArg e hu
    · simpa [FullPoly,map_ofNat] using congrArg e hv
    · simpa using congrArg e ((div_eq_div_iff (mark_den hA hz hu) (mark_den hA hw hv)).mp he)
  exact ⟨e.injective h.1,e.injective h.2⟩

variable [IsGalois ℚ E]

theorem octic_card (hA : A ≤ -(2^60)) (hu : FullPoly (A:E) u=0) :
    ((minpoly ℚ (u^3)).aroots E).toFinset.card = 8 := by
  have ht := (card_rootSet_eq_natDegree_iff_of_splits
    (minpoly.ne_zero (IsIntegral.of_finite ℚ (u^3))) (IsGalois.splits ℚ (u^3))).mpr
      (Algebra.IsSeparable.isSeparable ℚ _)
  simp only [rootSet_def,Finset.coe_sort_coe,Fintype.card_coe] at ht
  rw [ht,octic_minpoly hA hu,(Orbit93.monic_P _).natDegree_map _,Orbit93.degree_P]

theorem orbit_lower (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) : 8 ≤ (orbitSet (1-u) (Z-Z^2*u)).card := by
  let t := (1-u)/(Z-Z^2*u)
  let get (r : E) := if h : ∃ g : E ≃ₐ[ℚ] E, g t = r then h.choose (u^3) else 0
  have recover (g : E ≃ₐ[ℚ] E) : get (g t) = g (u^3) := by
    have h : ∃ f : E ≃ₐ[ℚ] E, f t = g t := ⟨g,rfl⟩
    unfold get
    rw [dite_eq_left h,map_pow,map_pow]
    apply congrArg (· ^ 3)
    refine (ratio_unique hA (Z:=h.choose Z) (W:=g Z) ?_ ?_ ?_ ?_ ?_).2
    · simpa using congrArg h.choose hz
    · simpa using congrArg g hz
    · simpa [FullPoly,map_ofNat] using congrArg h.choose hu
    · simpa [FullPoly,map_ofNat] using congrArg g hu
    · simpa [t] using h.choose_spec
  rw [← octic_card hA hu]
  apply Finset.card_le_card_of_surjOn get
  intro r hr
  have he := (mem_aroots.mp (Multiset.mem_toFinset.mp hr)).2
  obtain ⟨g,hg⟩ := minpoly.exists_algEquiv_of_root
    (IsIntegral.of_finite ℚ (u^3)).isAlgebraic he
  exact ⟨g.symm t,orbit_mem_iff.mpr ⟨g.symm,rfl⟩,(recover g.symm).trans
    (g.symm_apply_eq.mpr hg.symm)⟩

theorem orbit_range (hA : A ≤ -(2^60)) (hz : Z^2+Z+1=0)
    (hu : FullPoly (A:E) u=0) :
    (orbitSet (1-u) (Z-Z^2*u)).card ∈ Finset.Icc 8 48 :=
  mem_Icc.mpr ⟨orbit_lower hA hz hu,cover_orbit_le hz hu⟩
end
end Global366.Mark24
#print axioms Global366.Mark24.ratio_unique
#print axioms Global366.Mark24.orbit_range
