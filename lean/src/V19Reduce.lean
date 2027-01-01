import V19Exact

namespace Erdos366.FiniteImage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer

variable {S : Type} [CommRing S] {ι : Type}
abbrev pair (a b : S) := Ideal.span ({a,b} : Set S)

/-- The same two defining relations are imposed on every coordinate. -/
def drop (a b : S) : (ι → S) →ₗ[S] (ι → (S ⧸ pair a b)) :=
  LinearMap.pi (fun i => (pair a b).mkQ.comp (LinearMap.proj i))

theorem drop_surj (a b : S) :
    Function.Surjective (drop (ι:=ι) a b) := by
  intro y
  choose x hx using fun i => (pair a b).mkQ_surjective (y i)
  exact ⟨x,funext hx⟩

theorem drop_zero (a b : S) (x : ι → S) :
    drop a b x = 0 ↔ ∃ y z : ι → S, a • y + b • z = x := by
  constructor
  · intro h
    have ht (i) : x i ∈ pair a b :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrFun h i)
    choose y z hz using fun i => Ideal.mem_span_pair.mp (ht i)
    refine ⟨y,z,?_⟩
    funext i
    change a * y i + b * z i = x i
    rw [mul_comm a,mul_comm b,hz]
  · rintro ⟨y,z,rfl⟩
    funext i
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_pair.mpr
      ⟨y i,z i,by change y i * a + z i * b = a * y i + b * z i
                  rw [mul_comm a,mul_comm b]⟩)

variable {M : Type} [AddCommGroup M] [Module S M]
theorem descend (a b : S) (f : (ι → S) →ₗ[S] M)
    (ha : ∀ y, a • f y = 0) (hb : ∀ y, b • f y = 0) :
    ∃ g : (ι → (S ⧸ pair a b)) →ₗ[S] M, ∀ y, g (drop a b y) = f y := by
  have hk : LinearMap.ker (drop (ι:=ι) a b) ≤ LinearMap.ker f := by
    intro x hx
    obtain ⟨y,z,rfl⟩ := (drop_zero a b x).mp hx
    rw [LinearMap.mem_ker,map_add,map_smul,map_smul,ha,hb,add_zero]
  let e := (drop (ι:=ι) a b).quotKerEquivOfSurjective (drop_surj a b)
  refine ⟨((LinearMap.ker (drop a b)).liftQ f hk).comp e.symm.toLinearMap,fun y => ?_⟩
  change ((LinearMap.ker (drop a b)).liftQ f hk) (e.symm (e (Submodule.Quotient.mk y))) = f y
  rw [e.symm_apply_apply]
  rfl

end
end Erdos366.FiniteImage
