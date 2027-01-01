import CubeExpansion

namespace CubeTail366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Paired366 Mixed366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 12000

open Three366 QuarticGlobal
variable {p : Nat.Primes} {w C s Y : PadicAlgCl p.val} {t : ℝ}

theorem nonunit (hp : p.val=3) {b : ℕ} (hb : b % 9=4)
    (h1 : JExact ((b:PadicAlgCl p.val)+1) 0 0)
    (hy : JExact Y 0 0) (hsq : Y^2 = -(b:PadicAlgCl p.val))
    (hw : JExact w 1 0) (eq : w^4 - 8*Y*w^3 + 18*w^2 - 27 = 0) :
    JExact w 1 (1/3) := by
  obtain ⟨hc,h6,h4⟩ := constants hp hb hy
  have h3 := coeff3 hp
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
  have j := hr.tighten ht
  have s2 : JBound (r^2) (2/3) (-2/3) := by
    rw [pow_two]
    exact (j.mul j).mono (by norm_num) (by norm_num)
  have s3 := cube_derivative hp j
  have s4 : JBound (r^4) (4/3) 0 := by
    rw [show r^4=r^3*r by ring]
    exact (s3.mul j).mono (by norm_num) (by norm_num)
  have prod : JBound (4*Y*((b:PadicAlgCl p.val)+1)*w) 1 (1/3) := by
    rw [e]
    have u := (hc.mul h1.bound).sub_min ((h6.mul h1.bound).mul s2)
    exact ((u.sub_min (h4.bound.mul s3)).sub_min (h3.bound.mul s4)).mono
      (by norm_num) (by norm_num)
  have out := prod.div hL
  rw [mul_div_cancel_left₀ _ hL.val.ne] at out
  exact (out.exact hw.val).mono (by norm_num)

end
end CubeTail366
#print axioms CubeTail366.nonunit
