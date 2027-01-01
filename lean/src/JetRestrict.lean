import JetAdd
import JetSizedCyclic
/-! Measure modules over either coefficient ring as modules over A. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} (F : Fontaine p)

theorem sized_zero (M : Type) [AddCommGroup M] [Module F.A M] [Subsingleton M] :
    Sized F M 0 := by
  constructor
  · exact .step bot_le fun a _ _ _ => Cyc.nonneg F a
  · refine ⟨fun _ => 0, sub_zero _, ?_⟩
    intro U V _ ε he
    refine ⟨1, F.T.one_mem, one_ne_zero, ?_, ?_⟩
    · intro x _
      rw [Subsingleton.elim (1 • x) (0 : M)]
      exact U.zero_mem
    · simpa [ord] using he

variable {S : Type} [CommRing S] (up : F.A →+* S)

def RSize (M : Type) [AddCommGroup M] [Module S M] (r : ℝ) : Prop :=
  letI : Module F.A M := Module.compHom M up
  Sized F M r

def RLength (M : Type) [AddCommGroup M] [Module S M] : ℝ :=
  letI : Module F.A M := Module.compHom M up
  length F M

theorem RSize.eq_length {M : Type} [AddCommGroup M] [Module S M] {r : ℝ}
    (h : RSize F up M r) : RLength F up M = r := by
  let _ : Module F.A M := Module.compHom M up
  exact Sized.eq_length F (M := M) h

#print axioms sized_zero
#print axioms RSize.eq_length
end
end Global366.Jet
