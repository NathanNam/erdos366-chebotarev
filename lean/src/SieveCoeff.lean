import CubeTernary

namespace Sieve366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticInput CubeTail366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {p : Nat.Primes} {X : PadicAlgCl p.val} {n : ℕ}

/-- The factor five in the derivative of the fifth power restores the digit. -/
theorem fifth_jet (hp : p.val=5) :
    JExact ((5:PadicAlgCl p.val)^5) 5 5 := by
  have h5 : VExact p.val (5:PadicAlgCl p.val) 1 := by
    simpa only [ite_eq_left hp,Nat.cast_ofNat] using
      VExact.prime (p:=p.val) (show Nat.Prime 5 by decide)
  have b5 : JBound (5:PadicAlgCl p.val) 0 0 := by
    simpa using JBound.natCast (p:=p.val) 5
  refine ⟨by simpa using h5.pow 5,fun j => ?_⟩
  have e := (j.proxy h5.bound).pow 5
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,mul_one] at e ⊢
  apply (e.der_iff le_rfl).mpr
  have k := (h5.coe.bound.mul (h5.coe.pow 4).bound).mul (b5.der j)
  norm_num [PadicComplex.coe_eq,map_ofNat] at k ⊢
  exact k

theorem coefficient (hp : p.val=5) (hn : (n+1).factorization 5=5)
    (hX : X^2=-(n:PadicAlgCl p.val)) : ∃ b : Bool, JExact (8*(X+ε b)) 5 5 := by
  have div : 5^5 ∣ n+1 :=
    ((show Nat.Prime 5 by decide).pow_dvd_iff_le_factorization (Nat.succ_ne_zero n)).mpr hn.ge
  have val : VExact p.val ((n+1:ℕ):PadicAlgCl p.val) 5 := by
    have z := (intVal p (B:=↑(n+1:ℕ)) (by omega)).val
    simpa only [Int.cast_natCast, Int.natAbs_natCast,
      show (n+1).factorization p.val=5 by rwa [hp], Nat.cast_ofNat] using z
  have prod : JExact ((X+1)*(X-1)) 5 5 := by
    have bd : JBound ((n+1:ℕ):PadicAlgCl p.val) 5 5 := by
      obtain ⟨k,hk⟩ := div
      rw [hk,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      exact ((fifth_jet hp).bound.mul (JBound.natCast k)).mono (by norm_num) (by norm_num)
    rw [show (X+1)*(X-1) = -((n+1:ℕ):PadicAlgCl p.val) by
      push_cast; linear_combination hX]
    exact (bd.exact val).neg
  have two : VExact p.val ((2:ℕ):PadicAlgCl p.val) 0 :=
    (unit_of_nat (p:=p) (a:=2) (by rw [hp]; decide)).val
  have xu : JBound X 0 0 := by
    have v := (unit_of_nat (p:=p) (a:=n) (by rw [hp]; omega)).neg
    rw [← hX] at v
    simpa using ((v.mono (show (0:ℝ)-0 ≤ 0 by norm_num)).of_pow two).bound
  have z : JExact (8:PadicAlgCl p.val) 0 0 := by
    simpa using unit_of_nat (p:=p) (a:=8) (by rw [hp]; decide)
  have h2 : VExact p.val (2:PadicAlgCl p.val) 0 := by simpa using two
  rcases marked_base 0 (.inl rfl) (by norm_num : (3:ℝ)≤5) h2
      (prod.mono (by norm_num)) with ⟨_,h⟩|⟨_,h⟩
  · have d := prod.div ((xu.sub JExact.one.bound).exact h)
    rw [mul_div_cancel_right₀ _ h.ne] at d
    exact ⟨true,by simpa [ε] using z.mul d⟩
  · have d := prod.div ((xu.add JExact.one.bound).exact h)
    rw [mul_div_cancel_left₀ _ h.ne] at d
    exact ⟨false,by simpa [ε,sub_eq_add_neg] using z.mul d⟩

end
end Sieve366
#print axioms Sieve366.fifth_jet
#print axioms Sieve366.coefficient
