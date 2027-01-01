module
public import RealModel
public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import OAI.NumberTheory.Transcendence.Arith.Local.Adic
import all RealModel
import all OAI.NumberTheory.Beal.Jets.FontaineWitt

/-! The actual tilt and Teichmüller representatives underlying the chosen prism. -/

namespace Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local
open WittVector

set_option autoImplicit false
set_option maxHeartbeats 1000000

public instance not_unit_OC (p : Nat.Primes) : Fact (¬IsUnit (p.val : OC p)) :=
  ⟨p_mem_maximalIdeal _ _⟩

public abbrev Tilt (p : Nat.Primes) := PreTilt (OC p) p

public instance tilt_domain (p : Nat.Primes) : IsDomain (Tilt p) :=
  PreTilt.isDomain _ _ _ valuation_integers _

public noncomputable def reduction (p : Nat.Primes) : (prism p).A →+* Tilt p :=
  constantCoeff

public noncomputable def bracket (p : Nat.Primes) (z : Tilt p) : (prism p).A :=
  teichmuller p.val z

public theorem ker_reduction (p : Nat.Primes) :
    RingHom.ker (reduction p) = Ideal.span ({(p.val : (prism p).A)} : Set _) :=
  ker_constantCoeff

public theorem reduction_bracket (p : Nat.Primes) (z : Tilt p) :
    reduction p (bracket p z) = z :=
  teichmuller_coeff_zero p.val z

public theorem reduction_surjective (p : Nat.Primes) : Function.Surjective (reduction p) :=
  fun z => ⟨bracket p z, reduction_bracket p z⟩

public theorem theta_bracket (p : Nat.Primes) (z : Tilt p) :
    (prism p).θ (bracket p z) = (z.untilt : ℂ_[p]) :=
  WittBuild.θ_t z

public theorem bracket_mem (p : Nat.Primes) (z : Tilt p) :
    bracket p z ∈ (prism p).T := ⟨z,rfl⟩

public theorem bracket_zero (p : Nat.Primes) : bracket p 0 = 0 := teichmuller_zero p.val

public theorem bracket_ne_zero (p : Nat.Primes) {z : Tilt p} (hz : z ≠ 0) :
    bracket p z ≠ 0 := by
  intro h
  exact hz ((reduction_bracket p z).symm.trans ((congrArg (reduction p) h).trans (map_zero _)))

public theorem bracket_reduction (p : Nat.Primes) (t : (prism p).A) (ht : t ∈ (prism p).T) :
    bracket p (reduction p t) = t := by
  change t ∈ MonoidHom.mrange (WittBuild.t p) at ht
  obtain ⟨x,rfl⟩ := ht
  exact congrArg (bracket p) (reduction_bracket p x)

#print axioms ker_reduction
#print axioms theta_bracket
#print axioms bracket_reduction

end Global366.Jet.L62
