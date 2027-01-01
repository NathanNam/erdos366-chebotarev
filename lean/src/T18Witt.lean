module
public import L62TiltData
import all L62TiltData
import all RealModel
import all OAI.NumberTheory.Beal.Jets.FontaineWitt

namespace Erdos366.Transport
open OAI.NumberTheory.Beal.Jets Global366 Global366.Jet.L62
set_option autoImplicit false
set_option maxHeartbeats 2400000

public theorem frob_add (p : Nat.Primes) (a b : ℕ) (x : (prism p).A) :
    (prism p).frob a ((prism p).frob b x) = (prism p).frob (a+b) x := by
  change WittVector.map (WittBuild.φ p a).toRingHom
    (WittVector.map (WittBuild.φ p b).toRingHom (x : WittBuild.W p)) =
    WittVector.map (WittBuild.φ p (a+b)).toRingHom (x : WittBuild.W p)
  apply WittVector.ext
  intro i
  simp only [WittVector.map_coeff]
  change (((x : WittBuild.W p).coeff i) ^ (p.val ^ b)) ^ (p.val ^ a) =
    ((x : WittBuild.W p).coeff i) ^ (p.val ^ (a+b))
  rw [← pow_mul, mul_comm, pow_add]

public theorem frob_zero (p : Nat.Primes) (x : (prism p).A) : (prism p).frob 0 x = x :=
  ((prism p).frob 0).injective (frob_add p 0 0 x)

public theorem frob_bracket (p : Nat.Primes) (u : Tilt p) :
    (prism p).frob 1 (bracket p u) = bracket p (u ^ p.val) := by
  simpa only [pow_one] using (show (prism p).frob 1 (bracket p u) =
    bracket p (u ^ (p.val ^ 1)) from WittBuild.Φ_t p 1 u)

end Erdos366.Transport
