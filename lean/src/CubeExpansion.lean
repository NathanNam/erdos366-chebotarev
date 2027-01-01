import MixedRigid

namespace CubeTail366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Mixed366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

open Three366 QuarticGlobal
variable {p : Nat.Primes} {w C s Y : PadicAlgCl p.val} {t : ℝ}

theorem expansion {b : ℕ} (hy : Y^2 = -(b:PadicAlgCl p.val))
    (eq : w^4 - 8*Y*w^3 + 18*w^2 - 27 = 0)
    (r : PadicAlgCl p.val) (hr : w=3*(r+Y)) :
    4*Y*(b+1)*w=(1-7*(b:PadicAlgCl p.val))*(b+1)-6*(b+1)*r^2-4*Y*r^3-3*r^4 := by
  rw [hr] at eq ⊢
  rw [show (b:PadicAlgCl p.val) = -Y^2 by linear_combination hy]
  linear_combination (1/27)*eq

theorem constants (hp : p.val = 3) {b : ℕ} (hb : b % 9 = 4)
    (hy : JExact Y 0 0) :
    JBound (1-7*(b:PadicAlgCl p.val)) 2 1 ∧
    JBound (6:PadicAlgCl p.val) 1 0 ∧ JExact (4*Y) 0 0 := by
  have h3 := coeff3 hp
  refine ⟨?_,?_,?_⟩
  · have e : (1-7*(b:PadicAlgCl p.val)) = -(3*3*↑(7*(b/9)+3)) := by
      have v : (7:PadicAlgCl p.val)*b = 1+9*↑(7*(b/9)+3) := by
        exact_mod_cast (show 7*b=1+9*(7*(b/9)+3) by omega)
      rw [v]
      ring
    rw [e]
    have a := ((h3.mul h3).bound.mul (JBound.natCast (7*(b/9)+3))).neg
    exact a.mono (by norm_num) (by norm_num)
  · have c := (JBound.natCast (p:=p.val) 2).mul h3.bound
    norm_num at c
    exact c
  · have h2 : VExact p.val (2:PadicAlgCl p.val) 0 := by
      simpa only [ite_eq_right (show p.val ≠ 2 by omega)] using (VExact.two (p:=p.val))
    have e := h2.pow 2
    norm_num at e
    have z : JBound (4:PadicAlgCl p.val) 0 0 := by simpa using JBound.natCast (p:=p.val) 4
    simpa using (z.exact e).mul hy

theorem cube_derivative (hp : p.val=3) (hh : JBound s (1/3) (-1)) :
    JBound (s^3) 1 (1/3) := by
  refine ⟨(hh.val.pow 3).mono (by norm_num),fun j => ?_⟩
  have e := (j.proxy hh.val).pow 3
  norm_num only [Nat.cast_ofNat,Nat.reduceSub] at e ⊢
  apply (e.der_iff (by norm_num)).mpr
  have k := ((coeff3 hp).val.coe.bound.mul (hh.val.coe.pow 2)).mul (hh.der j)
  norm_num [PadicComplex.coe_eq,map_ofNat] at k ⊢
  exact k.mono (by norm_num)

end
end CubeTail366
#print axioms CubeTail366.expansion
#print axioms CubeTail366.constants
#print axioms CubeTail366.cube_derivative
