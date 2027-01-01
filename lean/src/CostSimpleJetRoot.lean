import CostJet

/-! The square root of −(a−1) detects a prime of multiplicity one.
The logarithmic laws keep all errors integral, even for this nonunit. -/
namespace Global366.Cost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} (F : Fontaine p)
variable {X t U : ℂ_[p]} {a : ℕ}

theorem simple_sqrt (ha : 1<a) (hp : 5 ≤ p.val) (hm : (a-1).factorization p.val = 1)
    (hx : X^2 = ((-(a:ℤ):ℤ):ℂ_[p])+1) :
    VExact p.val X (1/2) ∧ VExact p.val (F.D X) (-1/2) := by
  have hm1 : UJet F (-1) := ⟨VExact.one.neg, by simpa using intD F (-1)⟩
  have ho : JetOrder F (X^2) 1 := by
    have h := (nat_order F (show 0<a-1 by omega)).mul hm1
    have hh : ((a-1:ℕ):ℂ_[p])*(-1) = X^2 := by
      rw [hx,Nat.cast_sub (by omega)]
      push_cast
      ring
    rwa [hh,hm] at h
  have vx2 : VExact p.val (X^2) 1 := by simpa using ho.1
  have vx : VExact p.val X (1/2) := by simpa using vx2.of_pow (by decide)
  have d : VExact p.val (F.D (X^2)) 0 := by
    simpa using ho.exact (show ¬p.val ∣ 1 by simp; omega)
  have hL : VExact p.val (logD F (X^2)) (-1) := by simpa [logD] using d.div vx2
  have hE : VBound p.val (logD F (X^2)-2*logD F X) 0 :=
    Jet93.log_two (logRule F) vx.ne
  have he : VExact p.val (2*logD F X) (-1) := by
    simpa using hL.sub_of_lt hE (by norm_num)
  have hlog : VExact p.val (logD F X) (-1) := by
    have h2 := unit2 (p:=p) (by omega)
    simpa only [mul_div_cancel_left₀ _ h2.ne,sub_zero] using he.div h2
  refine ⟨vx,?_⟩
  convert vx.mul hlog using 1
  · simp
  · ring

theorem simple_rhs (hp : 5 ≤ p.val) (vx : VExact p.val X (1/2))
    (dx : VExact p.val (F.D X) (-1/2)) :
    VExact p.val (logD F (8*(X+1))) (-1/2) := by
  have h8 : UJet F 8 := ⟨unit8 (by omega), by simpa using intD F 8⟩
  have hy : VExact p.val (X+1) 0 := by
    rw [add_comm]
    exact VExact.one.add_of_lt vx.bound (by norm_num)
  have hy' := D_shift F (vx.bound.mono (by norm_num : (0:ℝ)≤1/2))
    (integralOne F).1 (integralOne F).2
  have dy : VExact p.val (F.D (X+1)) (-1/2) := by
    simpa using dx.add_of_lt hy' (by norm_num)
  have hl : VExact p.val (logD F (X+1)) (-1/2) := by simpa [logD] using dy.div hy
  have h : VBound p.val (logD F (8*(X+1))-logD F 8-logD F (X+1)) 0 :=
    logRule F h8.1.ne hy.ne
  have herr : VBound p.val (logD F (8*(X+1))-logD F (X+1)) 0 := by
    apply (h.add h8.log).congr
    ring
  simpa using hl.add_of_lt herr (by norm_num)

theorem simple_cube (hp : 5 ≤ p.val)
    (ht : VExact p.val (U^3) 0) (hd : VExact p.val (F.D (U^3)) (-1/2)) :
    VExact p.val U 0 ∧ VExact p.val (F.D U) (-1/2) := by
  have hu : VExact p.val U 0 := by simpa using ht.of_pow (by decide)
  have hl : VExact p.val (logD F (U^3)) (-1/2) := by simpa [logD] using hd.div ht
  have he : VBound p.val (logD F (U^3)-3*logD F U) 0 :=
    Jet93.log_three _ _ (logRule F) hu.ne
  have hv : VExact p.val (3*logD F U) (-1/2) := by
    simpa using hl.sub_of_lt he (by norm_num)
  have h3 := unit3 (p:=p) (by omega)
  have h : VExact p.val (logD F U) (-1/2) := by
    simpa only [mul_div_cancel_left₀ _ h3.ne,sub_zero] using hv.div h3
  exact ⟨hu, by simpa using hu.mul h⟩

theorem simple_units (hp : 5 ≤ p.val) (vx : VExact p.val X (1/2))
    (ht : t^4-8*X*t^3+18*t^2-27=0) :
    VExact p.val t 0 ∧ VExact p.val (t-1) 0 ∧ VExact p.val (t+3) 0 ∧
    VExact p.val (t-3) 0 ∧ VExact p.val (8*(X+1)) 0 := by
  have rel (ε : ℂ_[p]) (he : ε^2=1) : (t-ε)*(t+3*ε)^3=8*(X+ε)*t^3 :=
    sub_eq_zero.mp ((Jet93.factorization t X ε he).trans ht)
  have hq (ε : ℂ_[p]) (he : ε^2=1) : VExact p.val (8*(X+ε)) 0 := by
    have hh := (unitSign he).add_of_lt vx.bound (by norm_num)
    rw [add_comm] at hh
    simpa using (unit8 (p:=p) (by omega)).mul hh
  have h1 : (1:ℂ_[p])^2=1 := by norm_num
  have vt := unitSignedRoot (by omega : 3<p.val) le_rfl h1 (hq _ h1) (rel _ h1)
  have h (ε : ℂ_[p]) (he : ε^2=1) :
      VExact p.val (t-ε) 0 ∧ VExact p.val (t+3*ε) 0 := by
    have h' : VExact p.val ((t-ε)*(t+3*ε)^3) 0 := by
      rw [rel _ he]
      simpa using (hq _ he).mul (vt.pow 3)
    have hb := vt.bound.add (sign3 (by omega : 3<p.val) he).bound
    obtain ⟨l,r⟩ := unitsOfProduct (vt.bound.sub (unitSign he).bound)
      (by simpa using hb.pow 3) h'
    exact ⟨l,by simpa using r.of_pow (by decide)⟩
  exact ⟨vt,(h 1 h1).1,by simpa using (h 1 h1).2,
    by simpa [sub_eq_add_neg] using (h (-1) (by norm_num)).2,hq _ h1⟩

end
end Global366.Cost
#print axioms Global366.Cost.simple_sqrt
#print axioms Global366.Cost.simple_rhs
#print axioms Global366.Cost.simple_cube
#print axioms Global366.Cost.simple_units
