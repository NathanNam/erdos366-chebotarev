import A64Raw
import C64Sharp

namespace Erdos366.Action
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 130000
open Set Filter

open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets Erdos366.Columns
variable (q : Nat.Primes) {S : Type} [CommRing S] (c : OC q →+* S) (hp : (q.val : S) = 0)
include hp

theorem roots (m : ℕ) : ∃ f : Tilt q →+* S, ∀ a : Tilt q,
    f a = c ((iterateFrobeniusEquiv (Tilt q) q m).symm a).untilt := by
  have hc : Ideal.span {(q.val : OC q)} ≤ RingHom.ker c := by
    rwa [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
  let g := Ideal.Quotient.lift _ c hc
  let j := (g.comp (PreTilt.coeff 0)).comp
    (iterateFrobeniusEquiv (Tilt q) q m).symm.toRingHom
  refine ⟨j,fun a => ?_⟩
  exact congrArg g (PreTilt.mk_untilt_eq_coeff_zero
    ((iterateFrobeniusEquiv (Tilt q) q m).symm a)).symm

def lifted (hp : (q.val : S) = 0) (m : ℕ) : (prism q).A →+* WittVector q.val S :=
  sendWitt q (roots q c hp m).choose

theorem lifted_bracket (m : ℕ) (a : Tilt q) :
    lifted q c hp m (bracket q a) =
      WittVector.teichmuller q.val (c ((iterateFrobeniusEquiv (Tilt q) q m).symm a).untilt) := by
  rw [lifted,send_bracket,(roots q c hp m).choose_spec]

end
end Erdos366.Action
