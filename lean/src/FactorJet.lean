import CubeTernary
import OAI.NumberTheory.Beal.Jets.FontaineWitt
import OAI.NumberTheory.Beal.Jets.FontaineDual

namespace Factor366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w Y : PadicAlgCl p.val} {d t q g : ℝ} {b : ℕ}

open Jets TrivSqZeroExt

def witness (F : Fontaine p) : Jet p.val where
  D x := F.D x
  add x y := by
    rw [show ((x+y:PadicAlgCl p):ℂ_[p]) = _ from map_add (algebraMap _ ℂ_[p]) x y]
    simpa using! F.D_add x y
  mul x y := by
    rw [show ((x*y:PadicAlgCl p):ℂ_[p]) = _ from map_mul (algebraMap _ ℂ_[p]) x y]
    simpa using! F.D_mul x y

theorem jet_prime (F : Fontaine p) : (witness F).D p.val = 1 := by
  have h := F.snd_dual_param
  have k : ‖(p.val:ℂ_[p])‖ ≤ 1 := by
    have c := (JBound.natCast (p:=p.val) p.val).val.coe
    simpa [VBound,PadicComplex.coe_eq] using c
  rw [Fontaine.param,map_sub,map_natCast,snd_sub,snd_natCast,F.D_of k,zero_sub,neg_inj] at h
  simpa [witness,PadicComplex.coe_eq] using h

theorem prime_max (h : JBound (p.val:PadicAlgCl p.val) 1 d) : d ≤ 0 := by
  have k := h.der (witness (Classical.choice (nonempty_fontaine p)))
  rw [jet_prime] at k
  exact (VExact.one (p:=p.val)).bound_iff.mp k

end
end Factor366
#print axioms Factor366.jet_prime
#print axioms Factor366.prime_max
