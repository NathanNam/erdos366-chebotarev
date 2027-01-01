import CostSimpleJetRoot

/-! The two quartic signs give unit factors. Differentiating the positive
sign modulo integral errors leaves the multiplier (t−3)². The negative
sign shows this multiplier is a unit. -/
namespace Global366.Cost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} (F : Fontaine p)
variable {X t W V Q : ℂ_[p]}

theorem simple_sum (hw : VExact p.val W 0) (hv : VExact p.val V 0)
    (ht : VExact p.val t 0) (hq : VExact p.val Q 0)
    (hd : VExact p.val (logD F Q) (-1/2)) (rel : W*V^3=Q*t^3) :
    VExact p.val (logD F W+3*logD F V-3*logD F t) (-1/2) := by
  have l (u v : ℂ_[p]) (hu : u ≠ 0) (hv' : v ≠ 0) :
      VBound p.val (logD F (u*v^3)-logD F u-3*logD F v) 0 := by
    have a : VBound p.val (logD F (u*v^3)-logD F u-logD F (v^3)) 0 :=
      logRule F hu (pow_ne_zero _ hv')
    have b : VBound p.val (logD F (v^3)-3*logD F v) 0 :=
      Jet93.log_three _ _ (logRule F) hv'
    apply (a.add b).congr
    ring
  have e := l W V hw.ne hv.ne
  rw [rel] at e
  convert hd.add_of_lt ((l Q t hq.ne ht.ne).sub e) (by norm_num) using 1
  ring

theorem simple_quartic (hp : 5 ≤ p.val) (vx : VExact p.val X (1/2))
    (dx : VExact p.val (F.D X) (-1/2))
    (h : t^4-8*X*t^3+18*t^2-27=0) :
    VExact p.val t 0 ∧ VExact p.val (F.D t) (-1/2) := by
  obtain ⟨ht,hw,hv,hn,hq⟩ := simple_units hp vx h
  have rel : (t-1)*(t+3)^3=8*(X+1)*t^3 := by linear_combination h
  have he := simple_sum F hw hv ht hq (simple_rhs F hp vx dx) rel
  have h3 := unit3 (p:=p) (by omega)
  have htw : VBound p.val (F.D t-F.D (t-1)) 0 := by
    simpa using D_shift F hw.bound (integralOne F).1 (integralOne F).2
  have htv : VBound p.val (F.D t-F.D (t+3)) 0 := by
    have h3d : VBound p.val (F.D 3) 0 := by simpa using intD F 3
    simpa using (D_shift F ht.bound h3.bound h3d).neg
  have herr : VBound p.val
      ((t+3)*t*(F.D t-F.D (t-1))+3*(t-1)*t*(F.D t-F.D (t+3))) 0 := by
    exact VBound.add (by simpa using (hv.mul ht).bound.mul htw)
      (by simpa using ((h3.mul hw).mul ht).bound.mul htv)
  have hm : VExact p.val ((t-1)*(t+3)*t) 0 := by simpa using (hw.mul hv).mul ht
  have hh : VExact p.val ((t-3)^2*F.D t) (-1/2) := by
    have hme : VExact p.val ((t-1)*(t+3)*t*(logD F (t-1)+3*logD F (t+3)-3*logD F t))
        (-1/2) := by simpa using hm.mul he
    convert hme.add_of_lt herr (by norm_num) using 1
    rw [← mul_logD F t,← mul_logD F (t-1),← mul_logD F (t+3)]
    ring
  have hn2 : VExact p.val ((t-3)^2) 0 := by simpa using hn.pow 2
  exact ⟨ht,by simpa only [mul_div_cancel_left₀ _ hn2.ne,sub_zero] using hh.div hn2⟩

theorem cover_simple {a : ℕ} {U : ℂ_[p]} (ha : 1<a) (hp : 5 ≤ p.val)
    (hm : (a-1).factorization p.val = 1)
    (hu : FullPoly ((-(a:ℤ):ℤ):ℂ_[p]) U = 0) :
    VExact p.val U 0 ∧ VExact p.val (F.D U) (-1/2) := by
  let w := ((-(a:ℤ):ℤ):ℂ_[p])
  obtain ⟨X,hX⟩ := IsAlgClosed.exists_pow_nat_eq (w+1) (show 0<2 by decide)
  let g := fun Y : ℂ_[p] => (U^3)^4-8*Y*(U^3)^3+18*(U^3)^2-27
  have he : g X * g (-X) = 0 := by
    rw [← hu]
    unfold g FullPoly
    unfold w at hX
    linear_combination -64*U^18*hX
  obtain ⟨Y,hY,hy⟩ : ∃ Y : ℂ_[p], Y^2=w+1 ∧ g Y=0 := by
    rcases mul_eq_zero.mp he with h|h
    · exact ⟨X,hX,h⟩
    · exact ⟨-X,by rw [neg_sq,hX],h⟩
  obtain ⟨vx,dx⟩ := simple_sqrt F ha hp hm hY
  obtain ⟨ht,dt⟩ := simple_quartic F hp vx dx (t:=U^3) hy
  exact simple_cube F hp ht dt

end
end Global366.Cost
#print axioms Global366.Cost.simple_sum
#print axioms Global366.Cost.simple_quartic
#print axioms Global366.Cost.cover_simple
