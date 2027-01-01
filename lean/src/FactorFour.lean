import FactorShift

namespace Factor366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w Y : PadicAlgCl p.val} {d t q g : ℝ} {b : ℕ}

theorem four (hp : p.val=3) (hb : b%9=4)
    (h1 : JExact ((b:PadicAlgCl p.val)+1) 0 0)
    (hy : JExact Y 0 0) (hsq : Y^2 = -(b:PadicAlgCl p.val))
    (hw : JExact w 1 d) (eq : w^4 - 8*Y*w^3 + 18*w^2 - 27 = 0) :
    d ≤ 1/3 := by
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
  have hc := (constants hp hb hy).1.mul h1.bound
  have a := (six hp).mul h1
  have h2 : VExact p.val ((2:ℕ):PadicAlgCl p.val) 0 :=
    (unit_of_nat (p:=p) (a:=2) (by rw [hp]; decide)).val
  have hr : VExact p.val r (1/3) := by
    have u := a.val.bound.mul (j.val.pow 2)
    have x := hc.val.sub_min u
    have l := ((h4.mul h1).mul hw).val
    have k := l.neg.add_of_lt (x.sub_min kj.val) (by norm_num)
    change VExact p.val (-(4*Y*(b+1)*w)+((1-7*(b:PadicAlgCl p.val))*(b+1)-6*(b+1)*r^2-3*r^4)) _ at k
    rw [show -(4*Y*(b+1)*w)+((1-7*(b:PadicAlgCl p.val))*(b+1)-6*(b+1)*r^2-3*r^4) =
         4*Y*r^3 by linear_combination -e] at k
    have z := k.div h4.val
    rw [mul_div_cancel_left₀ _ h4.val.ne] at z
    simpa using z.of_pow (by decide : (3:ℕ)≠0)
  have m := ((hc.sub_min hj).sub_min kj).sub_min ij
  have v : JBound (6*((b:PadicAlgCl p.val)+1)*r^2) 1 (min d (2/3)) := by
    rw [show 6*((b:PadicAlgCl p.val)+1)*r^2 =
      (1-7*(b:PadicAlgCl p.val))*(b+1)-4*Y*r^3-3*r^4-4*Y*(b+1)*w by linear_combination e]
    exact m.mono (by norm_num) (by simp only [le_min_iff]; grind)
  let s := min d (2/3)
  have lo : 1/3 < s := lt_min bad (by norm_num)
  have top : s ≤ 2/3 := min_le_right _ _
  have k := (v.tighten (a.val.mul (hr.pow 2)).bound).div a
  rw [mul_div_cancel_left₀ _ a.val.ne] at k
  have z : JExact r (1/3) (s-4/3) := by
    have f := ((k.exact (hr.pow 2)).mono
      (show (↑(2:ℕ):ℝ)*(1/3) - (5/3-s) ≤ _ by
        change _ ≤ min (_+(_-2*_)) (_+s)
        push_cast; apply le_min <;> norm_num <;> linarith)).of_pow h2
    exact ⟨hr,fun j' => (f.der j').mono (by push_cast; linarith)⟩
  have h := hw.div ((hy.add_of_lt z.bound (by norm_num)))
  rw [show w/(Y+r)=3 by unfold r; rw [show Y+(w/3-Y) = w/3 by ring,div_div_eq_mul_div]; field_simp [hw.val.ne]] at h
  have hh := three_max hp (h.bound.mono (by norm_num) le_rfl)
  simp only [mul_zero,sub_zero,zero_add,neg_zero] at hh
  grind

end
end Factor366
#print axioms Factor366.four
