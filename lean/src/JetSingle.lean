import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! A successive layer of a principal truncation. The inverse of division
is multiplication by the preceding power. Only left regularity of the
generator is used, so the ring itself need not be a domain. -/
namespace Global366.Jet
noncomputable section
set_option autoImplicit false

variable {S : Type} [CommRing S]

abbrev Trunc (x : S) (n : ℕ) := S ⧸ (Ideal.span ({x^n} : Set S))

def mk (x : S) (n : ℕ) : S →ₗ[S] Trunc x n :=
  (Ideal.span ({x^n} : Set S)).mkQ

theorem mk_zero_iff (x : S) (n : ℕ) (a : S) : mk x n a = 0 ↔ x^n ∣ a :=
  (Submodule.Quotient.mk_eq_zero _).trans Ideal.mem_span_singleton

theorem mk_surj (x : S) (n : ℕ) : Function.Surjective (mk x n) :=
  (Ideal.span ({x^n} : Set S)).mkQ_surjective

def lower (x : S) (n : ℕ) : Trunc x (n+1) →ₗ[S] Trunc x n :=
  (Ideal.span ({x^(n+1)} : Set S)).liftQ (mk x n) (by
    intro a ha
    exact LinearMap.mem_ker.mpr ((mk_zero_iff _ _ _).mpr
      ((pow_dvd_pow x (Nat.le_succ n)).trans (Ideal.mem_span_singleton.mp ha))))

theorem lower_mk (x : S) (n : ℕ) (a : S) : lower x n (mk x (n+1) a) = mk x n a := rfl

theorem lower_surj (x : S) (n : ℕ) : Function.Surjective (lower x n) := by
  intro a
  obtain ⟨b,rfl⟩ := mk_surj x n a
  exact ⟨mk x (n+1) b, lower_mk x n b⟩

def raise (x : S) (n : ℕ) : Trunc x 1 →ₗ[S] Trunc x (n+1) :=
  (Ideal.span ({x^1} : Set S)).mapQ (Ideal.span ({x^(n+1)} : Set S))
    (LinearMap.mulLeft S (x^n)) (by
      intro a ha
      have hx : x ∣ a := by simpa using Ideal.mem_span_singleton.mp ha
      change x^n * a ∈ Ideal.span ({x^(n+1)} : Set S)
      rw [Ideal.mem_span_singleton,pow_succ]
      exact mul_dvd_mul_left _ hx)

theorem raise_mk (x : S) (n : ℕ) (a : S) :
    raise x n (mk x 1 a) = mk x (n+1) (x^n * a) := rfl

theorem raise_injective {x : S} (hx : IsLeftRegular x) (n : ℕ) :
    Function.Injective (raise x n) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a
  obtain ⟨b,rfl⟩ := mk_surj x 1 a
  rw [raise_mk,mk_zero_iff,mk_zero_iff,pow_one,pow_succ,(hx.pow n).dvd_cancel_left]
  exact id

theorem raise_range (x : S) (n : ℕ) :
    LinearMap.range (raise x n) = LinearMap.ker (lower x n) := by
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    obtain ⟨b,rfl⟩ := mk_surj x 1 a
    rw [raise_mk,LinearMap.mem_ker,lower_mk,mk_zero_iff]
    exact dvd_mul_right _ _
  · intro z hz
    obtain ⟨a,rfl⟩ := mk_surj x (n+1) z
    rw [LinearMap.mem_ker,lower_mk,mk_zero_iff] at hz
    obtain ⟨b,rfl⟩ := hz
    exact ⟨mk x 1 b,raise_mk x n b⟩

def layer {x : S} (hx : IsLeftRegular x) (n : ℕ) :
    LinearMap.ker (lower x n) ≃ₗ[S] Trunc x 1 :=
  ((LinearEquiv.ofInjective _ (raise_injective hx n)).trans
    (LinearEquiv.ofEq _ _ (raise_range x n))).symm

theorem layer_mk {x : S} (hx : IsLeftRegular x) (n : ℕ) (a : S)
    (h : mk x (n+1) (x^n * a) ∈ LinearMap.ker (lower x n)) :
    layer hx n ⟨_,h⟩ = mk x 1 a := by
  apply (layer hx n).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  exact (raise_mk x n a).symm

end
end Global366.Jet

#print axioms Global366.Jet.mk_zero_iff
#print axioms Global366.Jet.mk_surj
#print axioms Global366.Jet.lower_mk
#print axioms Global366.Jet.lower_surj
#print axioms Global366.Jet.raise_mk
#print axioms Global366.Jet.raise_injective
#print axioms Global366.Jet.raise_range
#check Global366.Jet.layer
#print axioms Global366.Jet.layer
#print axioms Global366.Jet.layer_mk
