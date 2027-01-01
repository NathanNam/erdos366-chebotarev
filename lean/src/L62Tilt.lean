import L62TiltData
import JetFilteredPair
import Mathlib.LinearAlgebra.Isomorphisms

/-! Identify the concrete factors of the filtration with cyclic quotients of V₀.
The A-action on each quotient of V₀ is restriction along Witt reduction. -/

namespace Global366.Jet.L62
open SymStep OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith.Local

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def val0 (p : Nat.Primes) (z : Tilt p) : ℝ := ord p (z.untilt : ℂ_[p])

abbrev Vcyc (p : Nat.Primes) (z : Tilt p) :=
  Tilt p ⧸ Ideal.span ({z} : Set (Tilt p))

instance vcycModule (p : Nat.Primes) (z : Tilt p) : Module (prism p).A (Vcyc p z) :=
  Module.compHom (Vcyc p z) (reduction p)

theorem val0_bracket (p : Nat.Primes) (z : Tilt p) :
    val0 p z = ord p ((prism p).θ (bracket p z)) := by
  rw [theta_bracket, val0]

/-- The quotient equivalence induced by the constant Witt coefficient. -/
def factor_equiv (p : Nat.Primes) (t : (prism p).A) (z : Tilt p)
    (hz : reduction p t = z) : pairMod (prism p) t ≃ₗ[(prism p).A] Vcyc p z := by
  let I := Ideal.span ({z} : Set (Tilt p))
  let f : (prism p).A →ₗ[(prism p).A] Vcyc p z :=
    { toFun := fun x => I.mkQ (reduction p x)
      map_add' := by intro x y; rw [map_add, map_add]
      map_smul' := by
        intro a x
        change I.mkQ (reduction p (a * x)) = reduction p a • I.mkQ (reduction p x)
        rw [map_mul, ← map_smul, smul_eq_mul] }
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨u,rfl⟩ := I.mkQ_surjective y
    obtain ⟨x,rfl⟩ := reduction_surjective p u
    exact ⟨x,rfl⟩
  have hker : pairIdeal (prism p) t = LinearMap.ker f := by
    ext x
    rw [LinearMap.mem_ker]
    change x ∈ pairIdeal (prism p) t ↔ Submodule.Quotient.mk (p := I) (reduction p x) = 0
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_pair, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨u,v,rfl⟩
      have he : reduction p (p.val : (prism p).A) = 0 := by
        rw [← RingHom.mem_ker, ker_reduction]
        exact Ideal.mem_span_singleton_self _
      rw [map_add, map_mul, he, mul_zero, zero_add, map_mul, hz]
      exact dvd_mul_left _ _
    · rintro ⟨v,hv⟩
      obtain ⟨w,rfl⟩ := reduction_surjective p v
      have hd : (p.val : (prism p).A) ∣ x - w * t := by
        rw [← Ideal.mem_span_singleton, ← ker_reduction, RingHom.mem_ker,
          map_sub, map_mul, hz, hv, mul_comm, sub_self]
      obtain ⟨u,hu⟩ := hd
      exact ⟨u,w,by rw [mul_comm u, ← hu, sub_add_cancel]⟩
  exact (Submodule.quotEquivOfEq _ _ hker).trans (f.quotKerEquivOfSurjective hf)

theorem actual_factor (p : Nat.Primes) (t : (prism p).A) (ht : t ∈ (prism p).T)
    (hn : t ≠ 0) :
    ∃ z : Tilt p, z ≠ 0 ∧ val0 p z = ord p ((prism p).θ t) ∧
      Nonempty (pairMod (prism p) t ≃ₗ[(prism p).A] Vcyc p z) := by
  have h := bracket_reduction p t ht
  refine ⟨reduction p t, ?_, ?_, ⟨factor_equiv p t _ rfl⟩⟩
  · intro he
    exact hn (h.symm.trans ((congrArg (bracket p) he).trans (bracket_zero p)))
  · rw [val0_bracket, h]

theorem factor_of_tilt (p : Nat.Primes) (z : Tilt p) (hz : z ≠ 0) :
    ∃ t ∈ (prism p).T, t ≠ 0 ∧ val0 p z = ord p ((prism p).θ t) ∧
      Nonempty (Vcyc p z ≃ₗ[(prism p).A] pairMod (prism p) t) :=
  ⟨bracket p z, bracket_mem p z, bracket_ne_zero p hz, val0_bracket p z,
    ⟨(factor_equiv p _ z (reduction_bracket p z)).symm⟩⟩

#print axioms factor_equiv
#print axioms actual_factor
#print axioms factor_of_tilt

end
end Global366.Jet.L62
