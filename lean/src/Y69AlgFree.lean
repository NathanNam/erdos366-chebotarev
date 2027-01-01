import Y69AlgBase
import L62End
import OAI.NumberTheory.Beal.Jets.Over

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Global366 Global366.SymStep Global366.Jet
open Global366.Jet.L62 Global366.Jet.L63 OAI.NumberTheory.Beal.Jets

open Erdos366.Jets

/-- Identify the cutoff module over a free extension with a coordinate
product over the base ring. Work over A via the same restriction as aLength. -/
theorem coord_quotient {A S ι : Type} [CommRing A] [CommRing S] [Algebra A S]
    (e : S ≃ₗ[A] (ι → A)) (c t : A) :
    let J := Ideal.span ({c,t} : Set A)
    let I := Ideal.span ({algebraMap A S c, algebraMap A S t} : Set S)
    let _ := Module.compHom (S ⧸ I) (algebraMap A S)
    Nonempty ((S ⧸ I) ≃ₗ[A] (ι → A ⧸ J)) := by
  let J := Ideal.span ({c,t} : Set A)
  let I := Ideal.span ({algebraMap A S c, algebraMap A S t} : Set S)
  let _ : Module A (S ⧸ I) := Module.compHom (S ⧸ I) (algebraMap A S)
  let q : S →ₗ[A] (S ⧸ I) :=
    { toFun := I.mkQ
      map_add' := map_add I.mkQ
      map_smul' := by
        intro a x
        rw [Algebra.smul_def, ← smul_eq_mul]
        exact map_smul I.mkQ _ _ }
  let f : S →ₗ[A] (ι → A ⧸ J) :=
    { toFun := fun x i => J.mkQ (e x i)
      map_add' := by intro x y; ext i; rw [map_add e,Pi.add_apply,map_add]; rfl
      map_smul' := by intro a x; ext i; rw [map_smul e,Pi.smul_apply,map_smul]; rfl }
  have hf : Function.Surjective f := by
    intro y
    choose x hx using fun i => J.mkQ_surjective (y i)
    refine ⟨e.symm x,funext fun i => ?_⟩
    change J.mkQ (e (e.symm x) i) = _
    rw [e.apply_symm_apply,hx]
  have hker : LinearMap.ker q = LinearMap.ker f := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    change I.mkQ x = 0 ↔ (fun i => J.mkQ (e x i)) = 0
    rw [show I.mkQ x = 0 ↔ x ∈ I from Submodule.Quotient.mk_eq_zero I, Ideal.mem_span_pair]
    constructor
    · rintro ⟨u,v,rfl⟩
      funext i
      apply (Submodule.Quotient.mk_eq_zero J).mpr
      rw [mul_comm u, mul_comm v, ← Algebra.smul_def, ← Algebra.smul_def, map_add,
        map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      exact Ideal.mem_span_pair.mpr ⟨e u i,e v i,by rw [mul_comm c,mul_comm t]⟩
    · intro h
      have hx (i : ι) : e x i ∈ J :=
        (Submodule.Quotient.mk_eq_zero J).mp (congrFun h i)
      choose u v huv using fun i => Ideal.mem_span_pair.mp (hx i)
      refine ⟨e.symm u, e.symm v, e.injective ?_⟩
      rw [mul_comm (e.symm u), mul_comm (e.symm v), ← Algebra.smul_def, ← Algebra.smul_def,
        map_add, map_smul, map_smul, e.apply_symm_apply, e.apply_symm_apply]
      funext i
      rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm c,mul_comm t]
      exact huv i
  exact ⟨((q.quotKerEquivOfSurjective I.mkQ_surjective).symm.trans
    (Submodule.quotEquivOfEq _ _ hker)).trans (f.quotKerEquivOfSurjective hf)⟩

theorem master_refined {p : Nat.Primes} (E : Type) [Field E] [NumberField E]
    {z : Tilt p} (hz : z ≠ 0) (L : ℕ) :
    RRefined (prism p) (algebraMap (prism p).A ((prism p).R E))
      (((prism p).R E) ⧸ floorIdeal E z L)
      ((Fintype.card (Over.Ix E) : ℝ) * (L * ord p ((prism p).θ (bracket p z)))) := by
  let A := (prism p).A
  let S := (prism p).R E
  let e : S ≃ₗ[A] (Over.Ix E → A) := ((Over.basis E).baseChange A).equivFun
  have h := coord_quotient e ((p.val:A)^L) (bracket p z)
  rw [map_pow,map_natCast] at h
  let J := Ideal.span ({(p.val:S)^L, algebraMap A S (bracket p z)} : Set S)
  let _ : Module A (S ⧸ J) := Module.compHom (S ⧸ J) (algebraMap A S)
  obtain ⟨q⟩ := h
  have hr := sum_refined (prism p) (fun _ : Over.Ix E => Trunc p z L)
    (fun _ => L * ord p ((prism p).θ (bracket p z)))
    (fun _ => cut_refined p _ (bracket_mem p z) (bracket_ne_zero p hz) L)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hr
  exact refined_equiv (prism p) q.symm hr

end
end Erdos366.Cyclic
