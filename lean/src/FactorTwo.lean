import FactorJet

namespace Factor366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {p : Nat.Primes} {w Y : PadicAlgCl p.val} {n : ℕ} {d q gain : ℝ}

private lemma two_val (hp : p.val=2) : VExact p.val (2:PadicAlgCl p.val) 1 := by
  simpa only [ite_eq_left hp] using (VExact.two (p:=p.val))

private lemma four_exact (hp : p.val=2) : JExact (4:PadicAlgCl p.val) 2 2 := by
  have ht := two_val hp
  have hv := ht.mul ht
  norm_num at hv
  refine ⟨hv,fun j => ?_⟩
  have y := j.mul_err ht.bound ht.bound
  have z := hv.coe.bound.mul ((JExact.two_of ht).der j)
  norm_num only [show (2:PadicAlgCl p.val)*2=4 by norm_num,
    show (1:ℝ)+1=2 by norm_num] at y
  apply (y.add (z.mono (by norm_num))).congr
  simp only [PadicComplex.coe_eq,map_ofNat]
  ring

/-- At order two, differentiating the four itself retains both digits. -/
theorem binary_shift (hp : p.val=2) (hn : 0<n) (h4 : 4 ∣ n)
    (hy : Y^2 = -(n:PadicAlgCl p.val)) : JExact (Y+1) 0 (-1/2) := by
  let m : ℝ := padicValNat p.val n
  have hn' : JExact (Y^2) m (m-1) := by
    rw [hy]
    exact (JExact.natCast hn.ne').neg
  have hs : JBound (Y^2) 2 2 := by
    rw [hy]
    obtain ⟨k,hk⟩ := h4
    rw [hk,Nat.cast_mul,Nat.cast_ofNat]
    exact ((four_exact hp).bound.mul (JBound.natCast k)).neg.mono (by norm_num) (by norm_num)
  have lo := hn'.val.bound_iff.mp hs.val
  have two : VExact p.val ((2:ℕ):PadicAlgCl p.val) 1 := by simpa using two_val hp
  have y : JBound Y 1 (-1/2) := by
    by_cases h : 3 ≤ m
    · have u := hn'.of_pow two
      push_cast at u
      exact u.bound.mono (by linarith) (by linarith)
    have v := (hs.exact hn'.val).mono (show m-(m-2) ≤ 2 by linarith)
    have u := v.of_pow two
    push_cast at u
    exact u.bound.mono (by linarith) (by linarith)
  rw [add_comm]
  exact (JExact.one.add_of_lt y (by norm_num)).mono (by norm_num)

/-- A derivative estimate beyond order two would force a positive
    derivative valuation for the prime itself. -/
theorem binary_coefficient (hp : p.val=2) (hy : JExact (Y+1) 0 (-1/2))
    (h : JBound (8*(Y+1)) 3 d) : d ≤ 2 := by
  by_contra! ht
  have k := h.div hy
  rw [mul_div_cancel_right₀ _ hy.val.ne] at k
  let t := min (5/2:ℝ) d
  have k' : JBound (8:PadicAlgCl p.val) 3 t := by
    exact k.mono (by norm_num) (by unfold t; norm_num)
  have e : JExact ((2:PadicAlgCl p.val)^3) 3 (3-(3-t)) := by
    have a := (two_val hp).pow 3
    norm_num at a ⊢
    exact (k'.exact a).mono (by linarith)
  have three : VExact p.val ((3:ℕ):PadicAlgCl p.val) 0 := by
    simpa only [ite_eq_right (show p.val ≠ 3 by omega)] using
      (VExact.prime (p:=p.val) Nat.prime_three)
  have two := e.of_pow three
  push_cast at two
  have h2 : JBound (p.val:PadicAlgCl p.val) 1 (3/3-(3-t)-0) := by
    rw [show (p.val:PadicAlgCl p.val) = 2 by exact_mod_cast hp]
    exact two.bound.mono (by norm_num) le_rfl
  have v := prime_max h2
  have pos : 2<t := lt_min (by norm_num) ht
  linarith

/-- A better binary score forces derivative valuation greater than minus
    one in all three modes. -/
theorem binary_local (hp : p.val=2) (hw : VExact p.val w 0)
    (hg : hex.Local p q w gain) (ht : -1<gain) :
    ∃ d : ℝ, -1<d ∧ d≤0 ∧ JExact w 0 d := by
  have shift {b : Bool} {m : ℝ} (h : JBound (w-ε b) m (m-1)) (hm : 0<m) :
      ∃ d : ℝ, -1<d ∧ d≤0 ∧ JExact w 0 d := by
    have u : JExact (ε b:PadicAlgCl p.val) 0 0 := by
      cases b
      · exact JExact.one.neg
      · exact JExact.one
    have x := h.add_min u.bound
    rw [sub_add_cancel] at x
    exact ⟨_,lt_min (by linarith) (by norm_num),min_le_right _ _,x.exact hw⟩
  cases hg with
  | @inactive m D h hd bound =>
    have e := h.val.unique hw
    subst m
    norm_num [hp,vd,wild,Shape.n] at bound
    exact ⟨_,by linarith,by linarith,h⟩
  | active _ _ _ h hm _ _ _ _ _ => exact shift h (by simpa [hp,vd,wild,Shape.n] using hm)
  | light _ h hm _ => exact shift h (by simpa [hp,vd,wild,Shape.n] using hm)

private lemma binary_depth {C : PadicAlgCl p.val} (hp : p.val=2)
    (hc : JExact C 3 2) (eq : (w-1)*(w+3*1)^3 = C*w^3) :
    VExact p.val w 0 ∧ VExact p.val (w+3) (3/4) := by
  have t : VExact p.val (3*1:PadicAlgCl p.val) 0 := by
    simpa only [ite_eq_right (show p.val ≠ 3 by omega), Nat.cast_ofNat, mul_one] using
      (VExact.prime (p:=p.val) Nat.prime_three)
  have hw : VExact p.val w 0 := by
    have wn : w ≠ 0 := by intro h; rw [h] at eq; norm_num at eq
    obtain ⟨m,hm⟩ := VExact.exists (p:=p.val) wn
    by_cases hz : m = 0
    · rwa [hz] at hm
    have h := (hm.sub_of_ne VExact.one hz).mul ((hm.add_of_ne t hz).pow 3)
    rw [eq] at h
    have z := h.unique (hc.val.mul (hm.pow 3))
    push_cast at z
    rcases min_choice m 0 with h|h <;> rw [h] at z
    · have := min_le_right m (0:ℝ)
      rw [h] at this
      linarith
    · have := min_le_left m (0:ℝ)
      rw [h] at this
      linarith
  obtain ⟨a,b,hx,hy,dep,_,_⟩ := OrderJet.vals JExact.one hw (by omega)
    (hc.mono (by norm_num : (3:ℝ)-1 ≤ 2)) eq
  have ab : a=b := by
    by_contra h
    have v := hy.sub_of_ne hx (Ne.symm h)
    rw [show w+3*1-(w-1)=4 by ring] at v
    have e := v.unique (four_exact hp).val
    have f := min_le_left b a
    have t := min_le_right b a
    linarith
  rw [mul_one, show b=3/4 by linarith] at hy
  exact ⟨hw,hy⟩

/-- Writing y=w+3 makes the left side y⁴−4y³. The factor four
    in each derivative gives precision strictly above two. -/
theorem binary_fourth (hp : p.val=2) (hw : JExact w 0 d) (hlo : -1<d)
    (hv : VExact p.val (w+3) (3/4)) :
    JBound ((w+3)^4-4*(w+3)^3) 3 (5/2) := by
  have h : JBound (w+3) (3/4) (-1) := by
    have t := (hw.bound.add_min (JBound.natCast 3)).tighten hv.bound
    push_cast at t
    exact t.mono le_rfl (le_min hlo.le (by norm_num))
  have h2 : JBound ((w+3)^2) (3/2) (-1/4) := by
    rw [pow_two]
    exact (h.mul h).mono (by norm_num) (by norm_num)
  have h3 : JBound ((w+3)^3) (9/4) (1/2) := by
    rw [pow_succ]
    exact (h2.mul h).mono (by norm_num) (by norm_num)
  have h4 : JBound ((w+3)^4) 3 (5/2) := by
    refine ⟨(h.val.pow 4).mono (by norm_num),fun j => ?_⟩
    have t := (j.proxy h.val).pow 4
    norm_num only [Nat.cast_ofNat,Nat.reduceSub] at t
    apply (t.der_iff (by norm_num)).mpr
    have k := ((four_exact hp).val.coe.bound.mul (h.val.coe.pow 3)).mul (h.der j)
    norm_num [PadicComplex.coe_eq,map_ofNat] at k ⊢
    exact k.mono (by norm_num)
  exact h4.sub (((four_exact hp).bound.mul h3).mono (by norm_num) (by norm_num))

theorem binary_max (hp : p.val=2) (hn : 0<n) (h4 : 4 ∣ n)
    (hy : Y^2 = -(n:PadicAlgCl p.val))
    (eq : w^4-8*Y*w^3+18*w^2-27=0) (hg : hex.Local p q w gain) : gain ≤ -1 := by
  have u := binary_shift hp hn h4 hy
  have c : JExact (8*(Y+1)) 3 2 := by
    have v := (JExact.two_of (two_val hp)).pow_loss 3
    norm_num at v
    exact ⟨by simpa using v.val.mul u.val,fun j =>
      ((v.mul u).der j).mono (by norm_num)⟩
  have r : (w-1)*(w+3*1)^3=8*(Y+1)*w^3 := by linear_combination eq
  obtain ⟨hw,hv⟩ := binary_depth hp c r
  by_contra! ht
  obtain ⟨s,hs,_,j⟩ := binary_local hp hw hg ht
  have k := binary_fourth hp j hs hv
  rw [show (w+3)^4-4*(w+3)^3=8*(Y+1)*w^3 by linear_combination r] at k
  have z : JExact (w^3) 0 s := by
    have t := (j.mono (show (0:ℝ)-(-s) ≤ s by linarith)).pow_loss 3
    simpa using t
  have t := k.div z
  rw [mul_div_cancel_right₀ _ z.val.ne,sub_zero] at t
  have v := binary_coefficient hp u t
  exact (lt_min (by linarith) (by norm_num)).not_ge v

end
end Factor366
#print axioms Factor366.binary_shift
#print axioms Factor366.binary_coefficient
#print axioms Factor366.binary_local
#print axioms Factor366.binary_fourth
#print axioms Factor366.binary_max
