import FactorShift

namespace Factor366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w Y : PadicAlgCl p.val} {d t q g : ℝ} {b : ℕ}

variable {K : PadicAlgCl p.val}

theorem coeff18 (hp : p.val = 3) : JBound (18:PadicAlgCl p.val) 2 1 := by
  have h := (JBound.natCast (p:=p.val) 2).mul ((coeff3 hp).mul (coeff3 hp)).bound
  norm_num at h
  exact h

theorem coeff27 (hp : p.val = 3) : JExact (27:PadicAlgCl p.val) 3 3 := by
  have a := coeff3 hp
  have h : JExact ((3:PadicAlgCl p.val)^3) 3 3 := by
    refine ⟨by simpa using a.val.pow 3,fun j => ?_⟩
    have e := (j.proxy a.val.bound).pow 3
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,mul_one] at e ⊢
    apply (e.der_iff le_rfl).mpr
    have k := (a.val.coe.bound.mul (a.val.coe.pow 2).bound).mul (a.der j)
    norm_num [PadicComplex.coe_eq,map_ofNat] at k ⊢
    exact k
  norm_num at h
  exact h


theorem unmarked_val (hp : p.val = 3) (hc : VBound p.val K 1)
    (eq : w^4 + K*w^3 + 18*w^2 - 27 = 0) :
    VExact p.val w (3/4) := by
  have hn : w ≠ 0 := by intro h; rw [h] at eq; norm_num at eq
  obtain ⟨s,hs⟩ := VExact.exists (p:=p.val) hn
  have f := hs.pow 4
  have g := hc.mul (hs.bound.pow 3)
  have h := (coeff18 hp).val.mul (hs.bound.pow 2)
  have c := (coeff27 hp).val
  push_cast at f g h
  rcases lt_trichotomy s (3/4) with l|l|l
  · have t := (c.bound.sub_min h).sub_min g
    rw [show 27-18*w^2-K*w^3 = w^4 by linear_combination -eq] at t
    have := f.bound_iff.mp t
    exact False.elim ((lt_min (lt_min (by linarith) (by linarith)) (by linarith)).not_ge this)
  · rwa [l] at hs
  · have t := (f.bound.add_min g).add_min h
    rw [sub_eq_zero.mp eq] at t
    have := c.bound_iff.mp t
    exact False.elim ((lt_min (lt_min (by linarith) (by linarith)) (by linarith)).not_ge this)



theorem square_max (hp : p.val=3) (h : JBound ((3:PadicAlgCl p.val)^2) 2 d) : d ≤ 1 := by
  have t := h.exact (by simpa using (coeff3 hp).val.pow 2)
  have h2 : VExact p.val ((2:ℕ):PadicAlgCl p.val) 0 :=
    (unit_of_nat (p:=p) (a:=2) (by rw [hp]; decide)).val
  have c := (t.mono (show (2:ℝ)-(2-d) ≤ d by linarith)).of_pow h2
  have hh := three_max hp (c.bound.mono (by norm_num) le_rfl)
  push_cast at hh
  linarith

theorem w_powers (hw : JExact w (3/4) d) :
    JExact (w^2) (3/2) (3/4+d) ∧ JExact (w^3) (9/4) (3/2+d) ∧
      JExact (w^4) 3 (9/4+d) := by
  have a := hw.mono (show (3:ℝ)/4-(3/4-d) ≤ d by linarith)
  have k (i : ℕ) := a.pow_loss i
  refine ⟨?_,?_,?_⟩
  · convert k 2 using 1 <;> push_cast <;> ring
  · convert k 3 using 1 <;> push_cast <;> ring
  · convert k 4 using 1 <;> push_cast <;> ring

theorem deep_two (hp : p.val=3) (hb : 9 ∣ b) (hn : ¬ 27 ∣ b)
    (hsq : Y^2 = -(b:PadicAlgCl p.val)) (hw : JExact w (3/4) d)
    (eq : w^4 - 8*Y*w^3 + 18*w^2 - 27 = 0) : d ≤ 0 := by
  by_contra! hd
  obtain ⟨w2,w3,w4⟩ := w_powers hw
  have x := (w4.bound.add_min ((coeff18 hp).mul w2.bound)).sub_min (coeff27 hp).bound
  rw [show w^4+18*w^2-27=8*Y*w^3 by linear_combination eq] at x
  have k := x.div w3
  rw [mul_div_cancel_right₀ _ w3.val.ne] at k
  have u : JExact (8:PadicAlgCl p.val) 0 0 := by
    simpa using (unit_of_nat (p:=p) (a:=8) (by rw [hp]; decide))
  have l := k.div u
  rw [mul_div_cancel_left₀ _ u.val.ne] at l
  let j := min d (1/4)
  have hj : 0 < j := lt_min hd (by norm_num)
  have hj' : j ≤ d := min_le_left _ _
  have hj'' : j ≤ 1/4 := min_le_right _ _
  obtain ⟨c,hc⟩ := hb
  have z := (unit_of_nat (p:=p) (a:=c) (by rw [hp]; omega)).neg
  have a : Y^2 = 3^2*(-(c:PadicAlgCl p.val)) := by
    rw [hsq,hc]; push_cast; ring
  have vy : VBound p.val Y 1 := by
    have v := ((coeff3 hp).val.pow 2).mul z.val
    rw [← a] at v
    exact (v.of_pow (by decide : (2:ℕ)≠0)).bound.mono (by norm_num)
  have y := (l.tighten vy).mono le_rfl (show j ≤ _ by simp only [le_min_iff]; grind)
  have f := (y.mul y).div z
  rw [← pow_two,a,mul_div_cancel_right₀ _ z.val.ne] at f
  have hh := square_max hp (f.mono (by norm_num) le_rfl)
  grind

theorem deep_three (hp : p.val=3) (hy : JBound Y (3/2) (1/2))
    (hw : JExact w (3/4) d)
    (eq : w^4 - 8*Y*w^3 + 18*w^2 - 27 = 0) : d ≤ 1/4 := by
  by_contra! hd
  obtain ⟨w2,w3,w4⟩ := w_powers hw
  have e := (JBound.natCast (p:=p.val) 8).mul hy
  push_cast at e
  have x := ((coeff27 hp).bound.sub_min w4.bound).add_min (e.mul w3.bound)
  rw [show 27-w^4+8*Y*w^3 = 18*w^2 by linear_combination -eq] at x
  have v := (coeff18 hp).val.mul w2.val.bound
  have t := (x.tighten v).div w2
  rw [mul_div_cancel_right₀ _ w2.val.ne] at t
  have h2 : JExact (2:PadicAlgCl p.val) 0 0 := by
    simpa using unit_of_nat (p:=p) (a:=2) (by rw [hp]; decide)
  have k := t.div h2
  rw [show (18:PadicAlgCl p.val)/2 = 3^2 by norm_num] at k
  have hh := square_max hp (k.mono (by norm_num) le_rfl)
  grind

end
end Factor366
#print axioms Factor366.coeff18
#print axioms Factor366.coeff27
#print axioms Factor366.unmarked_val
#print axioms Factor366.square_max
#print axioms Factor366.w_powers
#print axioms Factor366.deep_two
#print axioms Factor366.deep_three
