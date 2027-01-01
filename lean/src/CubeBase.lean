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
private lemma coeff18 (hp : p.val = 3) : JBound (18:PadicAlgCl p.val) 2 1 := by
  have h := (JBound.natCast (p:=p.val) 2).mul ((coeff3 hp).mul (coeff3 hp)).bound
  norm_num at h
  exact h

private lemma coeff27 (hp : p.val = 3) : JExact (27:PadicAlgCl p.val) 3 3 := by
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


/-- A unit coefficient in a signed flag forces the second factor to have
    precisely the valuation of the root, even when the root is not a unit. -/
private lemma exact_shift (hp : p.val = 3)
    (hs : VExact p.val s 0) (hw : VExact p.val w t)
    (hc : VExact p.val C 0) (eq : (w-s)*(w+3*s)^3 = C*w^3) :
    0 ≤ t ∧ t ≤ 1 ∧ VExact p.val (w+3*s) t := by
  have h3 : VExact p.val (3*s) 1 := by simpa using (coeff3 hp).val.mul hs
  have R := hc.mul (hw.pow 3)
  rw [← eq] at R
  push_cast at R
  have pos : 0 ≤ t := by
    by_contra! neg
    have l := (hw.sub_of_lt hs.bound neg).mul ((hw.add_of_lt h3.bound (by linarith)).pow 3)
    have k := l.unique R
    push_cast at k
    linarith
  have e : VExact p.val (w+3*s) t := by
    rcases pos.eq_or_lt with h|h
    · exact hw.add_of_lt h3.bound (by linarith)
    have a := hw.sub_of_ne hs h.ne'
    rw [min_eq_right pos] at a
    obtain ⟨b,hb⟩ := VExact.exists (p:=p.val) (show w+3*s ≠ 0 from
      fun e => R.ne (by rw [e,zero_pow (by decide),mul_zero]))
    have k := (a.mul (hb.pow 3)).unique R
    push_cast at k
    rwa [show t=b by linarith]
  have lo := e.bound.sub hw.bound
  rw [add_sub_cancel_left] at lo
  exact ⟨pos,h3.bound_iff.mp lo,e⟩

private lemma derivative (hp : p.val = 3) (h₀ : 0 ≤ t) (h₁ : t ≤ 1)
    (hw : VExact p.val w t) (hc : JBound C 0 0)
    (eq : w^4 + C*w^3 + 18*w^2 - 27 = 0)
    (v : VExact p.val (w^2-9) (2*t)) :
    JExact w t 0 := by
  refine ⟨hw,fun j => ?_⟩
  have d0 : j.Proxy C 0 0 := ⟨hc.der_val,by rw [sub_zero]; exact hc.der j⟩
  have d1 : j.Proxy 18 0 1 := ⟨(coeff18 hp).der_val,by rw [sub_zero]; exact (coeff18 hp).der j⟩
  have d2 : j.Proxy 27 0 3 := ⟨(coeff27 hp).val.bound,by rw [sub_zero]; exact (coeff27 hp).der j⟩
  have x := j.proxy hw.bound
  have h := ((((x.pow 4).mono (by push_cast; linarith : 3*t ≤ (4:ℕ)*t)).add
    ((d0.mul (x.pow 3)).mono (by push_cast; linarith))).add
    ((d1.mul (x.pow 2)).mono (by push_cast; linarith))).sub (d2.mono (by linarith))
  rw [eq] at h
  have D := (h.der_iff le_rfl).mp (by rw [j.D_zero]; exact VBound.zero)
  have A := hw.coe.bound.mul D
  apply (v.coe.pow 2).cancel_left
  norm_num only [Nat.cast_ofNat,Nat.reduceSub] at A ⊢
  apply (A.mono (by linarith)).congr
  have f := congrArg (algebraMap (PadicAlgCl p.val) ℂ_[p.val]) eq
  simp only [PadicComplex.coe_eq,map_pow,map_ofNat,map_sub,map_add,map_mul,map_zero] at f ⊢
  linear_combination -3*j.D w*f

theorem unmarked_jet (hp : p.val = 3) (hw : VExact p.val w t)
    {Y : PadicAlgCl p.val} (hy : JBound Y 0 0)
    (hu : VExact p.val (Y+1) 0 ∧ VExact p.val (Y-1) 0)
    (eq : w^4 - 8*Y*w^3 + 18*w^2 - 27 = 0) :
    JExact w t 0 ∧ 0 ≤ t ∧ t ≤ 1 := by
  have h2 : VExact p.val (2:PadicAlgCl p.val) 0 := by
    simpa only [ite_eq_right (show p.val ≠ 2 by omega)] using (VExact.two (p:=p.val))
  have h8 : VExact p.val (8:PadicAlgCl p.val) 0 := by
    have a := h2.pow 3
    norm_num at a
    exact a
  have u : VExact p.val (8*(Y+1)) 0 := by simpa using h8.mul hu.1
  have v : VExact p.val (8*(Y-1)) 0 := by simpa using h8.mul hu.2
  obtain ⟨h0,h1,h⟩ := exact_shift hp VExact.one hw u (by linear_combination eq)
  have d := (exact_shift hp VExact.one.neg hw v (by linear_combination eq)).2.2
  have sq : VExact p.val (w^2-9) (2*t) := by
    rw [two_mul,show w^2-9 = (w+3*1)*(w+3*(-1)) by ring]
    exact h.mul d
  have a : JBound (-(8*Y)) 0 0 := by
    simpa using ((JBound.natCast (p:=p.val) 8).mul hy).neg
  have jet := derivative hp h0 h1 hw a (by linear_combination eq) sq
  exact ⟨jet,h0,h1⟩

theorem dichotomy (hp : p.val=3) (hw : VExact p.val w t)
    (hy : VExact p.val Y 0) (lo : 0 ≤ t) (hi : t ≤ 1)
    (eq : w^4 - 8*Y*w^3 + 18*w^2 - 27 = 0) : t=0 ∨ t=1 := by
  by_contra! h
  have h2 : VExact p.val (2:PadicAlgCl p.val) 0 := by
    simpa only [ite_eq_right (show p.val ≠ 2 by omega)] using (VExact.two (p:=p.val))
  have h8 : VExact p.val (8:PadicAlgCl p.val) 0 := by
    have a := h2.pow 3
    norm_num at a
    exact a
  have l := (h8.mul hy).mul (hw.pow 3)
  have r := ((hw.pow 4).bound.add_min ((coeff18 hp).val.mul (hw.pow 2).bound)).sub_min (coeff27 hp).val.bound
  rw [show 8*Y*w^3=w^4+18*w^2-27 by linear_combination -eq] at l
  have bad := l.bound_iff.mp r
  push_cast at bad
  exact (not_lt_of_ge bad) (lt_min (lt_min (by grind) (by grind)) (by grind))

end
end CubeTail366
#print axioms CubeTail366.unmarked_jet
#print axioms CubeTail366.dichotomy
