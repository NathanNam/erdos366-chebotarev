module
public import RealModel
import all RealModel
import all OAI.NumberTheory.Beal.Jets.FontaineWitt

/-! Reduction of the actual prism to the tilt via the constant Witt coordinate. -/

namespace Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local
open WittVector

set_option autoImplicit false
set_option maxHeartbeats 1000000

local instance (p : Nat.Primes) : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨p_mem_maximalIdeal _ _⟩

public theorem p_prime (p : Nat.Primes) : Prime (p.val : (prism p).A) := by
  have hp : (p.val : (prism p).A) ≠ 0 := by
    intro he
    have h := congrArg (prism p).θ he
    rw [map_natCast, map_zero] at h
    exact norm_ne_zero_iff.mp (Fontaine.normP_pos p).ne' h
  rw [← Ideal.span_singleton_prime hp]
  change (Ideal.span {(p.val : WittBuild.W p)}).IsPrime
  let _ : IsDomain (WittBuild.B p) :=
    PreTilt.isDomain _ _ _ valuation_integers _
  rw [← ker_constantCoeff]
  exact RingHom.ker_isPrime _

public theorem p_not_dvd (p : Nat.Primes) (t : (prism p).A)
    (ht : t ∈ (prism p).T) (hn : t ≠ 0) : ¬(p.val : (prism p).A) ∣ t := by
  change t ∈ MonoidHom.mrange (WittBuild.t p) at ht
  obtain ⟨x, rfl⟩ := ht
  intro hd
  change (p.val : WittBuild.W p) ∣ teichmuller p.val x at hd
  rw [← Ideal.mem_span_singleton, ← ker_constantCoeff, RingHom.mem_ker,
    constantCoeff_apply, teichmuller_coeff_zero] at hd
  exact hn (by rw [hd]; exact teichmuller_zero _)

#print axioms p_prime
#print axioms p_not_dvd

end Global366.Jet.L62
