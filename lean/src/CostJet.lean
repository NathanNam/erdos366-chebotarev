import BalanceWindow

/-! Detect divisibility of the exponent using the logarithmic jet.
We use the product law only modulo integral elements. -/
namespace Global366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith
open Read366 Profile366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes}

namespace Cost
variable {F : Fontaine p} {x y z U ζ s A : ℂ_[p]} {a m : ℕ} {c : ℝ}

def UJet (F : Fontaine p) (x : ℂ_[p]) : Prop := VExact p.val x 0 ∧ VBound p.val (F.D x) 0

theorem UJet.ok (h : UJet F x) : Integral F x := ⟨h.1.bound,h.2⟩

theorem UJet.mul (h : UJet F x) (hy : UJet F y) : UJet F (x*y) :=
  ⟨by simpa using h.1.mul hy.1,(h.ok.mul hy.ok).2⟩

theorem UJet.pow (h : UJet F x) (n : ℕ) : UJet F (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨.one,(integralOne F).2⟩
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem UJet.log (h : UJet F x) : VBound p.val (logD F x) 0 := by
  simpa [logD] using h.2.div h.1

def JetOrder (F : Fontaine p) (x : ℂ_[p]) (m : ℕ) : Prop :=
  VExact p.val x m ∧ VBound p.val (logD F x - (m:ℂ_[p])/p.val) 0

theorem JetOrder.mul (h : JetOrder F x m) (hy : UJet F y) : JetOrder F (x*y) m := by
  refine ⟨by simpa using h.1.mul hy.1,?_⟩
  have e : VBound p.val (logD F (x*y) - logD F x - logD F y) 0 :=
    logRule F h.1.ne hy.1.ne
  apply ((e.add h.2).add hy.log).congr
  ring

theorem JetOrder.cancel (h : JetOrder F (x*y) m) (hy : UJet F y) : JetOrder F x m := by
  refine ⟨by simpa only [mul_div_cancel_right₀ _ hy.1.ne,sub_zero] using h.1.div hy.1,?_⟩
  have e : VBound p.val (logD F (x*y) - logD F x - logD F y) 0 :=
    logRule F (left_ne_zero_of_mul h.1.ne) hy.1.ne
  apply ((h.2.sub e).sub hy.log).congr
  ring

theorem pv (p : Nat.Primes) : VExact p.val (p.val:ℂ_[p]) 1 := by
  simpa [PadicComplex.coe_eq] using (VExact.self (p:=p.val)).coe

theorem pow_order (F : Fontaine p) (m : ℕ) : JetOrder F ((p.val:ℂ_[p])^m) m := by
  refine ⟨by simpa using (pv p).pow m,?_⟩
  induction m with
  | zero =>
    rw [Nat.cast_zero,zero_div,sub_zero,pow_zero]
    exact UJet.log (x:=1) ⟨.one,(integralOne F).2⟩
  | succ m ih =>
    let q := (p.val:ℂ_[p])
    have e : VBound p.val (logD F (q^m*q) - logD F (q^m) - logD F q) 0 :=
      logRule F (pow_ne_zero m (pv p).ne) (pv p).ne
    have hq : logD F q = 1/q := by unfold q logD; rw [Dp]
    rw [hq] at e
    rw [pow_succ,Nat.cast_succ]
    apply (e.add ih).congr
    unfold q
    ring

theorem nat_order (F : Fontaine p) (ha : 0<a) : JetOrder F (a:ℂ_[p]) (a.factorization p.val) := by
  have hd : p.val^(a.factorization p.val) ∣ a := Nat.ordProj_dvd a p.val
  obtain ⟨b,hb⟩ := hd
  have h : (a:ℂ_[p])=(p.val:ℂ_[p])^(a.factorization p.val)*(b:ℂ_[p]) := by exact_mod_cast hb
  have hv := valNat p ha
  rw [h] at hv ⊢
  have hj := pow_order F (a.factorization p.val)
  apply hj.mul
  refine ⟨?_,by simpa using intD F (b:ℤ)⟩
  simpa only [mul_div_cancel_left₀ _ hj.1.ne,sub_self] using hv.div hj.1

theorem JetOrder.exact (h : JetOrder F x m) (hm : ¬p.val ∣ m) :
    VExact p.val (F.D x) ((m:ℝ)-1) := by
  have hn : 0<m := Nat.pos_of_ne_zero fun he => hm (he ▸ dvd_zero _)
  have hu := valNat p hn
  rw [Nat.factorization_eq_zero_of_not_dvd hm,Nat.cast_zero] at hu
  have hl := (hu.div (pv p)).add_of_lt h.2 (by norm_num)
  rw [add_sub_cancel] at hl
  simpa [sub_eq_add_neg] using h.1.mul hl

theorem JetOrder.divisible (h : JetOrder F x m) (hm : p.val ∣ m) :
    VBound p.val (F.D x) m := by
  have hb : VBound p.val ((m:ℂ_[p])/p.val) 0 := by
    obtain ⟨k,hk⟩ := hm
    rw [hk,Nat.cast_mul,mul_div_cancel_left₀ _ (pv p).ne]
    exact VBound.natCast _
  have hl := h.2.add hb
  rw [sub_add_cancel] at hl
  simpa using h.1.bound.mul hl

end Cost
end
end Global366

#print axioms Global366.Cost.nat_order
#print axioms Global366.Cost.JetOrder.exact
#print axioms Global366.Cost.JetOrder.divisible
