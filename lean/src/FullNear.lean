import FactorEnd

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal Factor366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w z Y ω : PadicAlgCl p.val} {d t q g : ℝ} {n : ℕ}

/-- At a ternary unit the quartic fixes the square modulo 9, with jet precision. -/
theorem unit_square (hp : p.val=3) (hw : JExact w 0 0) (hy : JBound Y 0 0)
    (hsq : Y^2=-(n:PadicAlgCl p.val)) (eq : w^4-8*Y*w^3+18*w^2-27=0) :
    JBound (w^2+64*(n:PadicAlgCl p.val)) 2 1 := by
  have h2 : JExact (w^2) 0 0 := by simpa [pow_two] using hw.mul hw
  have h3 : JExact (w^3) 0 0 := by simpa [pow_succ] using h2.mul hw
  have h := ((coeff27 hp).bound.sub_min ((coeff18 hp).mul h2.bound)).div h3
  rw [show 27-18*w^2=(w-8*Y)*w^3 by linear_combination -eq, mul_div_cancel_right₀ _ h3.val.ne] at h
  have y8 : JBound (8*Y) 0 0 := by simpa using (JBound.natCast 8).mul hy
  rw [show w^2+64*(n:PadicAlgCl p.val)=(w-8*Y)*(w+8*Y) by linear_combination 64*hsq]
  exact (h.mul (hw.bound.add y8)).mono (by norm_num) (by norm_num)

theorem integer_offset (hp : p.val=3) (ha : ¬3 ∣ n+1) (hw : JExact w 0 0)
    (hy : JBound Y 0 0) (hsq : Y^2=-(n:PadicAlgCl p.val))
    (eq : w^4-8*Y*w^3+18*w^2-27=0) :
    ∃ k : ℕ, JBound (w^2+1+3*(k:PadicAlgCl p.val)) 2 1 := by
  have h := unit_square hp hw hy hsq eq
  have hn : ¬ 3 ∣ n := by
    rintro ⟨l,rfl⟩
    have h3 : VBound p.val (64*((3*l:ℕ):PadicAlgCl p.val)) 1 := by
      have k := (JBound.natCast (p:=p.val) 64).val.mul ((coeff3 hp).val.bound.mul
        (JBound.natCast l).val)
      simpa using k
    have u := (h.val.mono (show (1:ℝ)≤2 by norm_num)).sub h3
    rw [add_sub_cancel_right] at u
    have hv := (hw.val.pow 2).bound_iff.mp u
    norm_num at hv
  have hn1 : n=3*(n/3)+1 := by omega
  let k := 64*(n/3)+21
  have hk : 1+3*(k:PadicAlgCl p.val)=64*(n:PadicAlgCl p.val) := by
    exact_mod_cast (show 1+3*k=64*n by unfold k; omega)
  exact ⟨k,by rwa [add_assoc,hk]⟩

theorem root_near (hp : p.val=3) (hz : VExact p.val z 0) {k : ℕ}
    (h : JBound ((z^3)^2+1+3*(k:PadicAlgCl p.val)) 2 1) :
    VBound p.val (z^2+1) (1/3) := by
  have u : VBound p.val (z^2) 0 := by simpa using hz.bound.pow 2
  have a := (coeff3 hp).val.bound.mul (JBound.natCast k).val
  have b := ((coeff3 hp).val.bound.mul u).mul (u.add VExact.one.bound)
  have r : VBound p.val ((z^2+1)^3) 1 := by
    rw [show (z^2+1)^3=((z^3)^2+1+3*(k:PadicAlgCl p.val))-3*k+3*z^2*(z^2+1) by ring]
    exact ((h.val.sub_min a).add_min b).mono (by norm_num)
  by_cases he : z^2+1=0
  · rw [he]; exact VBound.zero
  obtain ⟨v,hv⟩ := VExact.exists (p:=p.val) he
  have t := (hv.pow 3).bound_iff.mp r
  push_cast at t
  exact hv.bound.mono (by linarith)

end
end Full366
#print axioms Full366.unit_square
#print axioms Full366.integer_offset
#print axioms Full366.root_near
