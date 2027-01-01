import FactorJet

namespace Factor366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w Y : PadicAlgCl p.val} {d t q g : ℝ} {b : ℕ}

theorem three_max (hp : p.val=3) (h : JBound (3:PadicAlgCl p.val) 1 d) : d ≤ 0 := by
  apply prime_max (p:=p)
  rw [show (p.val:PadicAlgCl p.val)=3 by exact_mod_cast hp]
  exact h

theorem six (hp : p.val=3) : JExact (6:PadicAlgCl p.val) 1 0 := by
  have hu := unit_of_nat (p:=p) (a:=2) (by rw [hp]; decide)
  have hx := (coeff3 hp).mul hu
  norm_num at hx
  exact hx

theorem fourY (hp : p.val=3) (hy : JExact Y 0 0) : JExact (4*Y) 0 0 := by
  have hu := unit_of_nat (p:=p) (a:=4) (by rw [hp]; decide)
  simpa using hu.mul hy

theorem shift_min (hp : p.val=3) (hb : b%3=1)
    (h1 : JExact ((b:PadicAlgCl p.val)+1) 0 0)
    (hy : JExact Y 0 0) (hsq : Y^2 = -(b:PadicAlgCl p.val))
    (hw : JExact w 1 0) (eq : w^4 - 8*Y*w^3 + 18*w^2 - 27 = 0) :
    JBound (w/3-Y) (1/3) (-1) := by
  have h3 := coeff3 hp
  have h6 := (six hp).bound
  have h4 := fourY hp hy
  have hc : JBound (1-7*(b:PadicAlgCl p.val)) 1 0 := by
    have e : (1-7*(b:PadicAlgCl p.val)) = -(3*↑((7*b-1)/3)) := by
      have v : (7:PadicAlgCl p.val)*b = 1+3*↑((7*b-1)/3) := by
        exact_mod_cast (show 7*b=1+3*((7*b-1)/3) by omega)
      rw [v]
      ring
    rw [e]
    exact (h3.bound.mul (JBound.natCast _)).neg.mono (by norm_num) (by norm_num)
  let r := w/3-Y
  have e := expansion hsq eq r (by unfold r; ring)
  have hr : JBound r 0 (-1) := by
    have k := (hw.div h3).bound.sub_min hy.bound
    exact k.mono (by norm_num) (by norm_num)
  have hL : JExact (4*Y*((b:PadicAlgCl p.val)+1)) 0 0 := by simpa using h4.mul h1
  have r3 : VBound p.val (r^3) 1 := by
    apply h4.val.cancel_left
    rw [zero_add,show 4*Y*r^3 = (1-7*(b:PadicAlgCl p.val))*((b:PadicAlgCl p.val)+1)-6*((b:PadicAlgCl p.val)+1)*r^2-
      3*r^4-4*Y*((b:PadicAlgCl p.val)+1)*w by linear_combination e]
    have u := (hc.val.mul h1.val.bound).sub_min ((h6.val.mul h1.val.bound).mul (hr.val.pow 2))
    exact ((u.sub_min (h3.val.bound.mul (hr.val.pow 4))).sub_min
      (hL.val.bound.mul hw.val.bound)).mono (by norm_num)
  have ht : VBound p.val r (1/3) := by
    by_cases hz : r=0
    · rw [hz]; exact VBound.zero
    obtain ⟨l,hl⟩ := VExact.exists (p:=p.val) hz
    have k := (hl.pow 3).bound_iff.mp r3
    push_cast at k
    exact hl.bound.mono (by linarith)
  exact hr.tighten ht

theorem cube_jet {s : PadicAlgCl p.val} (hp : p.val=3) (hh : JBound s (1/3) (-1)) :
    JBound (s^3) 1 (2/3) := by
  refine ⟨(hh.val.pow 3).mono (by norm_num),fun j => ?_⟩
  have e := (j.proxy hh.val).pow 3
  norm_num only [Nat.cast_ofNat,Nat.reduceSub] at e ⊢
  apply (e.der_iff (by norm_num)).mpr
  have k := ((coeff3 hp).val.coe.bound.mul (hh.val.coe.pow 2)).mul (hh.der j)
  norm_num [PadicComplex.coe_eq,map_ofNat] at k ⊢
  exact k.mono (by norm_num)

end
end Factor366
#print axioms Factor366.three_max
#print axioms Factor366.six
#print axioms Factor366.fourY
#print axioms Factor366.shift_min
#print axioms Factor366.cube_jet
