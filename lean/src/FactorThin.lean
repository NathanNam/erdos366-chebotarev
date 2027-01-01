import FactorShift

namespace Factor366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w Y : PadicAlgCl p.val} {d t q g : ℝ} {b : ℕ}

theorem thin (hp : p.val=3) (hb : b%9=1 ∨ b%9=7)
    (h1 : JExact ((b:PadicAlgCl p.val)+1) 0 0)
    (hy : JExact Y 0 0) (hsq : Y^2 = -(b:PadicAlgCl p.val))
    (hw : JExact w 1 d) (eq : w^4 - 8*Y*w^3 + 18*w^2 - 27 = 0) :
    d ≤ 0 := by
  by_contra! bad
  let r := w/3-Y
  have e := expansion hsq eq r (by unfold r; ring)
  have h4 := fourY hp hy
  have h3 := coeff3 hp
  have j := shift_min hp (by omega) h1 hy hsq (hw.mono (by linarith)) eq
  have s3 : JBound (r^3) 1 (2/3) := cube_jet hp j
  have s4 : JBound (r^4) (4/3) 0 := by
    rw [show r^4=r^3*r by ring]
    exact (s3.mul j).mono (by norm_num) (by norm_num)
  have ij := ((h4.mul h1).mul hw).bound
  have hj := h4.bound.mul s3
  have kj := h3.bound.mul s4
  have s2 : JBound (r^2) (2/3) (-2/3) := by
    rw [pow_two]
    exact (j.mul j).mono (by norm_num) (by norm_num)
  have a := ((six hp).mul h1).bound.mul s2
  have c := ((ij.add_min a).add_min hj).add_min kj
  let k := (7*b-1)/3
  have u := unit_of_nat (p:=p) (a:=k) (by rw [hp]; unfold k; omega)
  have t : (7:PadicAlgCl p.val)*b=1+3*↑k := by
    exact_mod_cast (show 7*b=1+3*k by unfold k; omega)
  have v := u.neg.mul h1
  have hc : JBound (3*(-(k:PadicAlgCl p.val)*((b:PadicAlgCl p.val)+1))) 1 (min d (1/3)) := by
    rw [show 3*(-(k:PadicAlgCl p.val)*((b:PadicAlgCl p.val)+1)) =
      4*Y*(b+1)*w+6*(b+1)*r^2+4*Y*r^3+3*r^4 by linear_combination -e + ((b:PadicAlgCl p.val)+1)*t]
    exact c.mono (by norm_num) (by simp only [le_min_iff]; grind)
  have out := hc.div v
  rw [mul_div_cancel_right₀ _ v.val.ne] at out
  have h := three_max hp (out.mono (by norm_num) le_rfl)
  exact (lt_min (by norm_num) (by norm_num; assumption)).not_ge h

end
end Factor366
#print axioms Factor366.thin
