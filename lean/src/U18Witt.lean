module
public import T18Witt
import all L62TiltData
import all RealModel
import all OAI.NumberTheory.Beal.Jets.FontaineWitt

namespace Erdos366.Embedding
open OAI.NumberTheory.Beal.Jets Global366 Global366.Jet.L62
set_option autoImplicit false
set_option maxHeartbeats 2400000

public noncomputable def liftWitt (p : Nat.Primes) (r : Tilt p ≃+* Tilt p) :
    (prism p).A ≃+* (prism p).A :=
  RingEquiv.ofBijective (WittVector.map (p := p.val) r.toRingHom)
    ⟨WittVector.map_injective _ r.injective, WittVector.map_surjective _ r.surjective⟩

public theorem lift_bracket (p : Nat.Primes) (r : Tilt p ≃+* Tilt p) (u : Tilt p) :
    liftWitt p r (bracket p u) = bracket p (r u) :=
  WittVector.map_teichmuller p.val r.toRingHom u

public theorem lift_frob (p : Nat.Primes) (r : Tilt p ≃+* Tilt p) (s : ℕ) (x : (prism p).A) :
    (prism p).frob s (liftWitt p r x) = liftWitt p r ((prism p).frob s x) := by
  change WittVector.map (WittBuild.φ p s).toRingHom
    (WittVector.map r.toRingHom (x : WittBuild.W p)) =
    WittVector.map r.toRingHom (WittVector.map (WittBuild.φ p s).toRingHom (x : WittBuild.W p))
  apply WittVector.ext
  intro i
  simp only [WittVector.map_coeff]
  exact (map_pow r ((x : WittBuild.W p).coeff i) (p.val ^ s)).symm

end Erdos366.Embedding
