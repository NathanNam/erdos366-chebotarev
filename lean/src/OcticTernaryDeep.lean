import OcticLocal

/- In the eight-root family, a prime-three order of at least three in B
   gives an extra quarter of local gain on each of the eight roots. -/
namespace OcticScore
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal Three366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {p : Nat.Primes} {w K : PadicAlgCl p.val} {B : ℤ}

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


private lemma unmarked_val (hp : p.val = 3) (hc : JBound K 1 (1/2))
    (eq : w^4 + K*w^3 + 18*w^2 - 27 = 0) :
    VExact p.val w (3/4) := by
  have hn : w ≠ 0 := by intro h; rw [h] at eq; norm_num at eq
  obtain ⟨s,hs⟩ := VExact.exists (p:=p.val) hn
  have f := hs.pow 4
  have g := hc.val.mul (hs.bound.pow 3)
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

private lemma unmarked_der (hp : p.val = 3) (hc : JBound K 1 (1/2))
    (eq : w^4 + K*w^3 + 18*w^2 - 27 = 0) :
    JExact w (3/4) (1/4) := by
  have hw := unmarked_val hp hc eq
  refine ⟨hw,fun j => ?_⟩
  have d0 : j.Proxy K 0 (1/2) := ⟨hc.der_val,by rw [sub_zero]; exact hc.der j⟩
  have d1 : j.Proxy 18 0 1 := ⟨(coeff18 hp).der_val,by rw [sub_zero]; exact (coeff18 hp).der j⟩
  have d2 : j.Proxy 27 0 3 := ⟨(coeff27 hp).val.bound,by rw [sub_zero]; exact (coeff27 hp).der j⟩
  have x := j.proxy hw.bound
  have h := ((((x.pow 4).mono (by norm_num : (5:ℝ)/2 ≤ (4:ℕ)*(3/4:ℝ))).add
    ((d0.mul (x.pow 3)).mono (by norm_num))).add
    ((d1.mul (x.pow 2)).mono (by norm_num))).sub (d2.mono (by norm_num))
  rw [eq] at h
  have t := (h.der_iff le_rfl).mp (by rw [j.D_zero]; exact VBound.zero)
  have s := hw.coe.bound.mul t
  have v := (hw.pow 2).sub_of_lt ((coeff3 hp).val.pow 2).bound (by norm_num)
  apply (v.coe.pow 2).cancel_left
  norm_num only [Nat.cast_ofNat,Nat.reduceSub] at s ⊢
  apply (s.mono (by norm_num)).congr
  have f := congrArg (algebraMap (PadicAlgCl p.val) ℂ_[p.val]) eq
  simp only [PadicComplex.coe_eq,map_pow,map_ofNat,map_sub,map_add,map_mul,map_zero] at f ⊢
  linear_combination -3*j.D w*f



private lemma deep_coeff {x : PadicAlgCl p.val} (hp : p.val=3)
    (hx : x^2=(B:PadicAlgCl p.val)) (hb : B ≠ 0)
    (em : 3 ≤ B.natAbs.factorization p.val) : JBound (-(8*x)) 1 (1/2) := by
  have two : VExact p.val ((2:ℕ):PadicAlgCl p.val) 0 := by
    simpa only [Nat.cast_ofNat,ite_eq_right (show p.val≠2 by omega)] using
      (VExact.two (p:=p.val))
  have b := OcticInput.intVal p hb
  rw [← hx] at b
  have t := b.of_pow two
  push_cast at t
  have h : (3:ℝ) ≤ B.natAbs.factorization p.val := by exact_mod_cast em
  have u : JBound x 1 (1/2) := t.bound.mono (by linarith) (by linarith)
  have v := ((JBound.natCast (p:=p.val) 8).mul u).neg
  norm_num at v
  exact v

theorem deep_root {X : Qbar} {w : Fin 4 → Qbar} (h : Factored X w)
    (hx : X^2 = (B:Qbar)) (hb : B ≠ 0)
    (hp : p.val = 3) (σ : Qbar →+* PadicAlgCl p.val)
    (em : 3 ≤ B.natAbs.factorization p.val) : Gains σ w (-3) := by
  refine ⟨fun _ => -3/4,?_,by norm_num [Finset.sum_const]⟩
  intro i
  have root := h.map σ i
  unfold F at root
  have jet := unmarked_der (w:=σ (w i)) hp (deep_coeff hp (map_sq σ hx) hb em)
    (by linear_combination root)
  refine Local.inactive (m:=3/4) (D:=1/2) ?_ (by norm_num) ?_
  · rw [show (3:ℝ)/4 - 1/2 = 1/4 by norm_num]
    exact jet
  · norm_num [hp,vd,wild,n]

end
end OcticScore
#print axioms OcticScore.deep_root

