import V19TargetSlot

namespace Erdos366.FiniteImage
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Global366 Global366.Jet

variable {S ι : Type} [CommRing S] (z : S)

/-- Reduction of one jet modulo the cutoff. -/
def cutOne (ξ : S) (j : ℕ) : Trunc ξ j →ₗ[S] cutSlot z ξ j :=
  Submodule.factor (show Ideal.span ({ξ^j} : Set S) ≤ Ideal.span ({z,ξ^j} : Set S)
    from Ideal.span_mono (by simp))

variable (ξ : ι → S) (q : ι → ℕ)

def cutAll : Target ξ q →ₗ[S] (∀ i, cutSlot z (ξ i) (q i)) :=
  LinearMap.pi fun i => (cutOne z (ξ i) (q i)).comp (LinearMap.proj i)

theorem cutAll_apply (v : ι → S) (i : ι) :
    cutAll z ξ q (reduceAt ξ q v) i =
      (Ideal.span ({z,(ξ i)^(q i)} : Set S)).mkQ (v i) := rfl

theorem cutAll_surjective : Function.Surjective (cutAll z ξ q) := by
  intro y
  choose v hv using fun i => (Ideal.span ({z,(ξ i)^(q i)} : Set S)).mkQ_surjective (y i)
  exact ⟨reduceAt ξ q v,funext hv⟩

theorem cutAll_kernel :
    LinearMap.range (z • (LinearMap.id : Target ξ q →ₗ[S] Target ξ q)) =
      LinearMap.ker (cutAll z ξ q) := by
  ext y
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨v,rfl⟩ := reduce_surj ξ q x
    change cutAll z ξ q (z • reduceAt ξ q v) = 0
    rw [← map_smul]
    funext i
    rw [cutAll_apply]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    rw [Ideal.mem_span_pair]
    exact ⟨v i,0,by simp [Pi.smul_apply,mul_comm]⟩
  · obtain ⟨v,rfl⟩ := reduce_surj ξ q y
    intro h
    have hs (i : ι) : ∃ a b : S, a*z+b*(ξ i)^(q i) = v i := by
      have hi := congrFun h i
      rw [cutAll_apply] at hi
      exact Ideal.mem_span_pair.mp ((Submodule.Quotient.mk_eq_zero _).mp hi)
    choose a b hab using hs
    refine ⟨reduceAt ξ q a,?_⟩
    change z • reduceAt ξ q a = reduceAt ξ q v
    rw [← map_smul]
    symm
    apply sub_eq_zero.mp
    rw [← map_sub,reduce_zero_iff]
    intro i
    refine ⟨b i,?_⟩
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← hab i]
    ring

/-- The quotient with a single scalar on the whole target is the
product of the quotients by the corresponding two-generated ideals. -/
def cutEquiv :
    (Target ξ q ⧸ LinearMap.range (z • (LinearMap.id : Target ξ q →ₗ[S] Target ξ q))) ≃ₗ[S]
      (∀ i, cutSlot z (ξ i) (q i)) :=
  (Submodule.quotEquivOfEq _ _ (cutAll_kernel z ξ q)).trans
    ((cutAll z ξ q).quotKerEquivOfSurjective (cutAll_surjective z ξ q))

end
end Erdos366.FiniteImage
