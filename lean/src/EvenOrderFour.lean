import OcticLocal

/- At exact order four, differentiation of the coefficient loses no precision. -/
namespace OcticBinary
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {p : Nat.Primes} {w C s x : PadicAlgCl p.val} {B : ℤ}

private lemma two (hp : p.val=2) : VExact p.val (2:PadicAlgCl p.val) 1 := by
  simpa only [ite_eq_left hp] using (VExact.two (p:=p.val))

private lemma four (hp : p.val=2) : JExact (4:PadicAlgCl p.val) 2 2 := by
  have ht := two hp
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

lemma improve (hp : p.val=2) (hs : JExact s 0 0) (hsq : s^2=1)
    (hX : x^2=(B:PadicAlgCl p.val)) (div : (16:ℤ) ∣ B-1)
    (hc : JExact C 6 (6-1)) (eq : C=8*(x+s)) : JExact C 6 6 := by
  have h16 : JExact (16:PadicAlgCl p.val) 4 4 := by
    have v := (four hp).mul (four hp)
    norm_num at v
    exact v
  have h64 : JExact (64:PadicAlgCl p.val) 6 6 := by
    have v := h16.mul (four hp)
    norm_num at v
    exact v
  have hs16 : JExact (16*s) 4 4 := by simpa using h16.mul hs
  obtain ⟨k,hk⟩ := div
  have sub : JBound (64*((B-1:ℤ):PadicAlgCl p.val)) 10 10 := by
    have v := h64.bound.mul (h16.bound.mul (JBound.intCast (p:=p.val) k))
    rw [hk]
    norm_num at v ⊢
    exact v
  have C2 := hc.bound.mul hc.bound
  have full := ((C2.mono (by norm_num : (10:ℝ) ≤ 6+6) (by norm_num : (10:ℝ) ≤ _)).sub sub)
  have id : C*C - 64*((B-1:ℤ):PadicAlgCl p.val) = C*(16*s) := by
    rw [eq]
    push_cast
    linear_combination 64*hX-64*hsq
  rw [id] at full
  have ans := full.div hs16
  rw [mul_div_cancel_right₀ _ hs16.val.ne] at ans
  norm_num at ans
  exact ans.exact hc.val

lemma fourJet (hp : p.val=2) (hs : JExact s 0 0)
    (hw : VExact p.val w 0) (hc : JExact C 6 6)
    (eq : (w-s)*(w+3*s)^3=C*w^3) : JBound (w-s) (3/2) (3/2-1) := by
  obtain ⟨a,b,hx,hy,dep,ha,hb⟩ := OrderJet.vals hs hw (by omega)
    (hc.mono (by norm_num : (6:ℝ)-1 ≤ 6)) eq
  have h4 : JExact (4*s) 2 2 := by simpa using (four hp).mul hs
  have ab : a=b := by
    by_contra h
    have d := hy.sub_of_ne hx (Ne.symm h)
    rw [show w+3*s-(w-s)=4*s by ring] at d
    have v := d.unique h4.val
    have f := min_le_left b a
    have t := min_le_right b a
    linarith
  have h2 : VExact p.val (2*s) 1 := by simpa using (two hp).mul hs.val
  have h1 := h2.neg.add_of_lt hx.bound (by linarith)
  rw [show -(2*s)+(w-s)=w-3*s by ring] at h1
  refine ⟨hx.bound.mono (by linarith),fun j => ?_⟩
  let d := j.D (w-s)
  have px : j.Proxy (w-s) d a := j.proxy hx.bound
  have py : j.Proxy (w+3*s) d b := by
    have k : j.Proxy (4*s) 0 b :=
      ⟨h4.val.bound.mono (by linarith),by rw [sub_zero];exact (h4.der j).mono (by linarith)⟩
    have y := (px.mono ab.ge).add k
    rwa [show w-s+4*s=w+3*s by ring,add_zero] at y
  have pw : j.Proxy w d 0 := by
    have k : j.Proxy s 0 0 := ⟨hs.val.bound,by rw [sub_zero];exact hs.der j⟩
    have y := (px.mono ha).add k
    rwa [sub_add_cancel,add_zero] at y
  have pc : j.Proxy C 0 6 := ⟨hc.val.bound,by rw [sub_zero];exact hc.der j⟩
  have left := px.mul (py.pow 3)
  have right := pc.mul (pw.pow 3)
  rw [eq] at left
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,mul_zero,add_zero,dep] at left right
  have h := hw.coe.bound.mul (right.err.sub left.err)
  apply ((hy.coe.pow 2).mul (h1.coe.pow 2)).cancel_left
  norm_num only [Nat.cast_ofNat]
  apply (h.mono (by linarith)).congr
  have he := congrArg (algebraMap (PadicAlgCl p.val) ℂ_[p.val]) eq
  simp only [PadicComplex.coe_eq,map_add,map_sub,map_mul,map_pow,map_ofNat] at he ⊢
  unfold d
  linear_combination -3*j.D (w-s)*he

end
end OcticBinary

#print axioms OcticBinary.improve
#print axioms OcticBinary.fourJet
