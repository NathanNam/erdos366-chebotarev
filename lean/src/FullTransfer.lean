import FactorEnd

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape QuarticGlobal
set_option autoImplicit false

variable {p : Nat.Primes} {n : ℕ} {Y w : PadicAlgCl p.val} {d : ℝ}

/-- A derivative bound transferred through the marked quartic branch
survives division by the two units and multiplication by the other factor. -/
theorem transfer (hp : 3<p.val) (hsq : Y^2=-(n:PadicAlgCl p.val)) (b : Bool)
    (eq : (w-ε b)*(w+3*ε b)^3=8*(Y+ε b)*w^3) (hw : JExact w 0 0)
    (hy : JBound Y 0 0) (h : JBound (w-ε b) 3 d) :
    JBound ((n+1:ℕ):PadicAlgCl p.val) 3 (min 3 d) := by
  have h8 : JExact (8:PadicAlgCl p.val) 0 0 := by
    have he := (OcticInput.eight p).val
    simp only [OcticInput.shift,ite_eq_right (show p.val≠2 by omega),mul_zero] at he
    exact (show JBound (8:PadicAlgCl p.val) 0 0 by
      simpa using (JBound.natCast (p:=p.val) 8)).exact he
  have hw3 : JExact (w^3) 0 0 := by
    simpa [pow_succ] using (hw.mul hw).mul hw
  have h3 : JBound (3*ε b : PadicAlgCl p.val) 0 0 := by
    simpa using (JBound.natCast (p:=p.val) 3).mul (eps_jet p b).bound
  have hh := hw.bound.add h3
  have hc : JBound ((w+3*ε b)^3) 0 0 := by
    simpa [pow_succ] using (hh.mul hh).mul hh
  have hj := h.mul hc
  rw [eq] at hj
  have h₁ := (hj.div hw3)
  rw [mul_div_cancel_right₀ _ hw3.val.ne] at h₁
  have h₂ := h₁.div h8
  rw [mul_div_cancel_left₀ _ h8.val.ne] at h₂
  have h₃ := h₂.mul (hy.sub (eps_jet p b).bound).neg
  rw [show (Y+ε b)* -(Y-ε b) = ((n+1:ℕ):PadicAlgCl p.val) by
    cases b <;> simp [ε] <;> linear_combination -hsq] at h₃
  simpa only [add_zero, zero_add, mul_zero, sub_zero, neg_zero, ← min_assoc, min_self] using h₃

/-- At an ordinary prime in the successor, the square root of -n is a jet unit. -/
theorem recovery (hp : 3<p.val) (hsq : Y^2=-(n:PadicAlgCl p.val))
    (ha : (n+1).factorization p.val=3) : JBound Y 0 0 := by
  have hd : p.val ∣ n+1 := by
    by_contra hn
    rw [Nat.factorization_eq_zero_of_not_dvd hn] at ha
    omega
  have hn : ¬p.val ∣ n := by
    intro h
    have hu : p.val ∣ 1 := by simpa using Nat.dvd_sub hd h
    have := Nat.dvd_one.mp hu
    omega
  have hk := (CubeTail366.unit_of_nat hn).neg
  rw [← hsq] at hk
  have two : VExact p.val ((2:ℕ):PadicAlgCl p.val) 0 := by
    simpa only [Nat.cast_ofNat,ite_eq_right (show p.val≠2 by omega)] using
      (VExact.two (p:=p.val))
  have ht : JExact (Y^2) 0 (0-0) := by simpa using hk
  simpa using (ht.of_pow two).bound

end Full366

#print axioms Full366.transfer
#print axioms Full366.recovery
