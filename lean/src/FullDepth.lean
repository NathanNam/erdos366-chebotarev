import FactorEnd

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal Factor366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {Y w : PadicAlgCl p.val} {n : ℕ} {t g d : ℝ}

/-- When the jet bound lies strictly below the clipped value, the gain itself
    must be responsible for the minimum. -/
private theorem extract_gain
    (h : min (min 0 g) (-1/2) + 1/2 + 2*t/3 ≤ d) (k : d < 2*t/3) :
    g + 1/2 + 2*t/3 ≤ d := by
  have a : min (min 0 g) (-1/2) < -1/2 := by linarith
  have b := (min_lt_iff.mp a).resolve_right (lt_irrefl _)
  have c := (min_lt_iff.mp b).resolve_left (by norm_num)
  rwa [min_eq_right (show g ≤ 0 by linarith),min_eq_left c.le] at h

/-- At a positive ternary depth, the jet inequality alone controls the gain. -/
theorem depth_cap (hp : p.val=3) (hn : 0<n) (hf : Nat.Full 2 n)
    (ha : ¬3 ∣ n+1) (hsq : Y^2=-(n:PadicAlgCl p.val))
    (eq : w^4-8*Y*w^3+18*w^2-27=0)
    (hw : JExact w t (min (min 0 g) (-1/2) + 1/2 + 2*t/3)) (ht : 0<t) :
    g ≤ -1/2-Factor366.slope n*t := by
  have haz : ¬p.val ∣ n+1 := by rwa [hp]
  have alt := away_inputs hn hf haz hsq
  simp only [shift,ite_eq_right (by omega : p.val≠2),neg_zero] at alt
  obtain ⟨hy,hu⟩ := alt
  have y0 : JBound Y 0 0 := hy.elim (fun h => h.mono (by norm_num) le_rfl) (fun h => h.bound)
  obtain ⟨_,lo,hi⟩ := unmarked_jet hp hw.val y0 hu eq
  by_cases h : 3 ∣ n
  · have h9 : 9 ∣ n := hf 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h,hn.ne'⟩)
    have h2 : VExact p.val ((2:ℕ):PadicAlgCl p.val) 0 :=
      (unit_of_nat (p:=p) (a:=2) (by rw [hp]; decide)).val
    have bx := intVal p (B:=-(n:ℤ)) (by omega)
    rw [Int.cast_neg,Int.cast_natCast,← hsq,Int.natAbs_neg,Int.natAbs_natCast] at bx
    have y := bx.of_pow h2
    push_cast at y
    have m : (2:ℝ) ≤ n.factorization p.val := by
      exact_mod_cast (show 2 ≤ n.factorization p.val by
        rw [hp]; exact (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mp h9)
    have k := (JBound.natCast (p:=p.val) 8).val.mul (y.val.bound.mono (show (1:ℝ) ≤ _ by linarith))
    norm_num at k
    have v := unmarked_val (w:=w) hp k.neg (by linear_combination eq)
    have e := hw.val.unique v
    subst t
    by_cases h27 : 27 ∣ n
    · have m3 : (3:ℝ) ≤ n.factorization p.val := by
        exact_mod_cast (show 3 ≤ n.factorization p.val by
          rw [hp]; exact (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mp h27)
      have z := deep_three hp (y.bound.mono (by linarith) (by linarith)) hw eq
      rw [Factor366.slope,ite_eq_left (Or.inr h27)]
      linarith only [extract_gain z (by norm_num)]
    · have z := deep_two hp h9 h27 hsq hw eq
      rw [Factor366.slope,ite_eq_right (by omega : ¬(n%9=4 ∨ 27 ∣ n))]
      linarith only [extract_gain z (by norm_num)]
  have hm : n%3=1 := by omega
  have h1 : JExact ((n:PadicAlgCl p.val)+1) 0 0 := by simpa using unit_of_nat haz
  have y : JExact Y 0 0 := by
    have k := (unit_of_nat (p:=p) (a:=n) (by rwa [hp])).neg
    rw [← hsq] at k
    have h2 : VExact p.val ((2:ℕ):PadicAlgCl p.val) 0 :=
      (unit_of_nat (p:=p) (a:=2) (by rw [hp]; decide)).val
    simpa using (k.mono (show (0:ℝ)-0 ≤ 0 by norm_num)).of_pow h2
  have e := (dichotomy hp hw.val y.val lo hi eq).resolve_left ht.ne'
  subst t
  by_cases h4 : n%9=4
  · have z := Factor366.four hp h4 h1 y hsq hw eq
    rw [Factor366.slope,ite_eq_left (Or.inl h4)]
    linarith only [extract_gain z (by norm_num)]
  have z := thin hp (by omega) h1 y hsq hw eq
  rw [Factor366.slope,ite_eq_right (by omega : ¬(n%9=4 ∨ 27 ∣ n))]
  linarith only [extract_gain z (by norm_num)]

/-- Binary depth bound for an arbitrary jet, independently of reading mode. -/
theorem binary_cap (hp : p.val=2) (hn : 0<n) (h4 : 4 ∣ n)
    (hy : Y^2=-(n:PadicAlgCl p.val)) (eq : w^4-8*Y*w^3+18*w^2-27=0)
    (hw : JExact w 0 d) : d ≤ -1 := by
  have h2 : VExact p.val (2:PadicAlgCl p.val) 1 := by
    simpa only [ite_eq_left hp] using (VExact.two (p:=p.val))
  have u := binary_shift hp hn h4 hy
  have c : JExact (8*(Y+1)) 3 2 := by
    have v := (JExact.two_of h2).pow_loss 3
    norm_num at v
    exact ⟨by simpa using v.val.mul u.val,fun j =>
      ((v.mul u).der j).mono (by norm_num)⟩
  have r : (w-1)*(w+3*1)^3=8*(Y+1)*w^3 := by linear_combination eq
  obtain ⟨a,b,hx,hv,dep,_,_⟩ := OrderJet.vals JExact.one hw.val (by omega)
    (c.mono (by norm_num : (3:ℝ)-1 ≤ 2)) r
  have ab : a=b := by
    by_contra h
    have v := hv.sub_of_ne hx (Ne.symm h)
    rw [show w+3*1-(w-1)=4 by ring] at v
    have y := h2.mul h2
    norm_num at y
    have e := v.unique y
    have f := min_le_left b a
    have t := min_le_right b a
    linarith
  rw [mul_one, show b=3/4 by linarith] at hv
  by_contra! ht
  have k := binary_fourth hp hw ht hv
  rw [show (w+3)^4-4*(w+3)^3=8*(Y+1)*w^3 by linear_combination r] at k
  have z : JExact (w^3) 0 d := by
    have t := (hw.mono (show (0:ℝ)-(-d) ≤ d by linarith)).pow_loss 3
    simpa using t
  have t := k.div z
  rw [mul_div_cancel_right₀ _ z.val.ne,sub_zero] at t
  have v := binary_coefficient hp u t
  exact (lt_min (by linarith) (by norm_num)).not_ge v

end
end Full366
#print axioms Full366.depth_cap
#print axioms Full366.binary_cap
