import EvenOrderFour

/- Binary gains for all orders of the full integer in the square-root family. -/
namespace OcticBinary
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {p : Nat.Primes} {w C : PadicAlgCl p.val} {a : ℝ} {X : Qbar} {B : ℤ}
variable {u v : Fin 4 → Qbar}

def saved (m : ℕ) : ℝ :=
  if m=0 then 0 else if m=3 then 0.1998 else if m=4 then 0.9203
  else if m=5 then 0.8203 else 1.036+0.016*((m:ℝ)-6)

def rate (a : ℕ) (p : Nat.Primes) : ℝ :=
  OcticScore.rate a p + saved (a.factorization 2) * (if p.val=2 then 1 else 0)

theorem price (a : ℕ) : HasPrimeSum (rate a)
    (0.10006125*log a - log 2 - log 3 + saved (a.factorization 2)*log 2) :=
  (OcticScore.price _).add (HasPrimeSum.two.const_mul _)

private def q : ℝ := 3.87

def c1 (f : Bool) : ℝ := if f then 1.15 else 0.77
def c2 (f : Bool) : ℝ := if f then 2 else 1.54
def s1 (f : Bool) : ℝ := if f then 0.45321 else 0.18803
def s2 (f : Bool) : ℝ := if f then 0.89685 else 0.37606
def s3 (f : Bool) : ℝ := if f then 1.64992 else 0.75158
def slope (f : Bool) : ℝ := if f then 0.62560 else 0.30799

theorem numeric (f : Bool) :
    s1 f ≤ score q (hex.weightLog f) (c1 f) 0.5 ∧
    s2 f ≤ score q (hex.weightLog f) (c2 f) 1 ∧
    s3 f ≤ score q (hex.weightLog f) 3 2 ∧
    slope f ≤ score q (hex.weightLog f) 1 1 := by
  cases f <;> simp only [c1,c2,s1,s2,s3,slope,score,weightLog,q,
    ite_true,Bool.false_eq_true,ite_false] <;>
    exact ⟨by beal_num,by beal_num,by beal_num,by beal_num⟩

open Real in
theorem deep (f : Bool) (ha : 3 ≤ a) :
    s3 f+slope f*(a-3) ≤ score q (hex.weightLog f) a (a-1) := by
  have root : √((2:ℝ)*(2*3-2)) + (a-3) ≤ √((a-1)*(2*a-(a-1))) := by
    have z : √((2:ℝ)*(2*3-2)) ≤ 3 := by
      apply (sqrt_le_iff).mpr
      norm_num
    apply Real.le_sqrt_of_sq_le
    nlinarith only [sq_sqrt (by norm_num : 0 ≤ (2:ℝ)*(2*3-2)),
      mul_nonneg (sub_nonneg.mpr z) (sub_nonneg.mpr ha)]
  have main := mul_le_mul_of_nonneg_left root
    (show 0 ≤ exp (-(hex.weightLog f)/2)*√q by unfold q; positivity)
  have hh := mul_le_mul_of_nonneg_right (numeric f).2.2.2 (sub_nonneg.mpr ha)
  have hb := (numeric f).2.2.1
  unfold score at hb hh ⊢
  unfold q at hb hh main ⊢
  simp only [mul_one,show (2:ℝ)-1=1 by norm_num,sqrt_one] at hh
  linear_combination hb + hh + 200/287 * main

private lemma allow (hp : p.val=2) (f : Bool) {m c d v : ℝ}
    (jet : JBound (w-ε f) m (m-1)) (hm : 1 < m)
    (hc : c ≤ m) (hd : d ≤ m-1) (pos : 0 ≤ d) (dc : d ≤ c)
    (g : v ≤ score q (hex.weightLog f) c d) : hex.Local p q w v := by
  have zero : hex.vf p.val f = 0 := by cases f <;> norm_num [vf,vd,wild,n,hp]
  have z : hex.depth p.val f m = m := by rw [depth,zero]; norm_num [vd,wild,n,hp]
  refine Local.active f c d jet ?_ (by rwa [z]) (by rwa [z]) pos dc ?_
  · norm_num [wild,vd,n,hp];linarith
  · simpa only [zero,mul_zero,zero_add] using g


private lemma two (hp : p.val=2) (f : Bool)
    (jet : JBound (w-ε f) 2 (2-1)) : hex.Local p q w (s2 f) :=
  allow hp f jet (by norm_num) (c:=c2 f) (d:=1)
    (by cases f <;> norm_num [c2]) (by norm_num) (by norm_num)
    (by cases f <;> norm_num [c2]) (numeric f).2.1


private def target (m : ℕ) (f : Bool) := if m=3 then (-2:ℝ)
  else if m=4 ∨ m=5 then 4*s1 f else 4*s2 f+slope f*((m:ℝ)-6)

private lemma half (hp : p.val=2) (f : Bool)
    (jet : JBound (w-ε f) (3/2) (3/2-1)) : hex.Local p q w (s1 f) :=
  allow hp f jet (by norm_num) (c:=c1 f) (d:=0.5)
    (by cases f <;> norm_num [c1]) (by norm_num) (by norm_num)
    (by cases f <;> norm_num [c1]) (numeric f).1

private lemma linear (hp : p.val=2) (f : Bool)
    (jet : JBound (w-ε f) a (a-1)) (ha : a=2 ∨ 3≤a) :
    hex.Local p q w (s2 f+slope f*(a-2)) := by
  rcases ha with ha|ha
  · subst a
    simpa using two hp f jet
  have gain := deep f ha
  have lb : s2 f+slope f*(a-2) ≤ s3 f+slope f*(a-3) := by
    cases f <;> simp only [s2,s3,slope,ite_true,ite_false,Bool.false_eq_true] <;> linarith
  exact allow hp f jet (by linarith) le_rfl le_rfl (by linarith) (by linarith) (lb.trans gain)

private lemma test (hp : p.val=2) (f : Bool) (m : ℕ) (hm : 3 ≤ m)
    (roots : Fin 4 → PadicAlgCl p.val) (units : ∀ i, VExact p.val (roots i) 0)
    (hc : JExact C (m+2) (m+2-1))
    (extra : m=4 → JExact C 6 6)
    (eq : ∀ i, (roots i-ε f)*(roots i+3*ε f)^3=C*(roots i)^3)
    (prod : VExact p.val (∏ i, (roots i-ε f)) (m+2)) :
    ∃ d : Fin 4 → ℝ, (∀ i, hex.Local p q (roots i) (d i)) ∧ target m f ≤ ∑ i,d i := by
  have hs := QuarticGlobal.eps_jet p f
  by_cases h3 : m=3
  · subst m
    rw [show ((3:ℕ):ℝ)+2=5 by norm_num] at hc
    refine ⟨fun _ => -1/2,?_,by norm_num [target]⟩
    intro i
    simpa using OrderJet.binary_low hp hs (e:=5) (by norm_num)
      (units i) hc (eq i) q
  by_cases h4 : m=4
  · refine ⟨fun _ => s1 f,fun i => half hp f (fourJet hp hs (units i) (extra h4) (eq i)),
      by norm_num [target,h4]⟩
  let a (i) := padVal (roots i-ε f)
  have val (i : Fin 4) : VExact p.val (roots i-ε f) (a i) :=
    vExact_padVal (fun hz => prod.ne (Finset.prod_eq_zero (Finset.mem_univ i) hz))
  have high : (5:ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
  have total : ∑ i, a i = m+2 := QuarticGlobal.sum4 prod
  rw [show (m:ℝ)+2=(m:ℝ)-2+4 by ring] at hc
  have jet (i : Fin 4) := HarmonicTwo.jet (e:=(m:ℝ)-2) hp (by linarith)
    hs hc (eq i) (val i)
  by_cases h5 : m=5
  · refine ⟨fun _ => s1 f,fun i => half hp f ((jet i).1 (by norm_num [h5])),
      by norm_num [target,h5]⟩
  have hi : (6:ℝ) ≤ m := by exact_mod_cast (show 6 ≤ m by omega)
  have data (i : Fin 4) := (jet i).2 (by linarith)
  refine ⟨fun i => s2 f+slope f*(a i-2),?_,?_⟩
  · intro i
    apply linear hp f (data i).2
    rcases (data i).1 with h|h
    · exact Or.inl h
    have : m=6 ∨ 7≤m := by omega
    rcases this with t | t
    · left; norm_num [h,t]
    · right;linarith [show (7:ℝ) ≤ m by exact_mod_cast t]
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,total]
    norm_num [target,h3,h4,h5]
    ring_nf
    exact le_rfl


private lemma gain (h : Factored X u) (hx : X^2=(B:Qbar))
    (ha : B-1 ≠ 0) (hp : p.val=2) (σ : Qbar →+* PadicAlgCl p.val)
    (f : Bool) (m : ℕ) (hm : 3 ≤ m) (he : (B-1).natAbs.factorization p.val=m)
    (hc : JExact (8*(σ X+ε f)) (m+2) (m+2-1)) :
    OcticScore.Gains σ u (target m f) := by
  apply test hp f m hm (fun i => σ (u i)) (h.unit σ (by omega) hx)
    hc _ (h.eq_flag σ f) (h.exact_flag σ f hc.val)
  intro h4
  subst m
  have d := (p.property.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ha)).mpr h4.ge
  rw [hp,show (2:ℕ)^4=16 by decide] at d
  have div : (16:ℤ) ∣ B-1 := Int.natCast_dvd.mpr d
  rw [h4, Nat.cast_ofNat,show (4:ℝ)+2=6 by norm_num] at hc
  exact improve hp (QuarticGlobal.eps_jet p f) (by cases f <;> norm_num [ε])
    (map_sq σ hx) div hc rfl

private lemma joined (f : Bool) (m : ℕ) (hm : 3 ≤ m) :
    8*(0.10006125*m-1+saved m) ≤ target m f+target m (!f) := by
  by_cases h3 : m=3
  · norm_num [saved,target,h3]
  by_cases h4 : m=4
  · cases f <;> norm_num [saved,target,h4,s1]
  by_cases h5 : m=5
  · cases f <;> norm_num [saved,target,h5,s1]
  have hi : (6:ℝ) ≤ m := by exact_mod_cast (show 6 ≤ m by omega)
  have nz : m≠0 := by omega
  cases f <;> simp [saved,target,h3,h4,h5,nz,s2,slope] <;> linarith

theorem scores (h : Factored X u) (h' : Factored (-X) v)
    (hx : X^2=(B:Qbar)) (hb : B ≠ 0) (ha : B-1 ≠ 0)
    (hf : Nat.Full 2 B.natAbs) (hg : Nat.Full 3 (B-1).natAbs) :
    Scores u v 3.87 (rate (B-1).natAbs) := by
  intro p σ
  by_cases hp : p.val=2
  · by_cases hd : p.val ∣ (B-1).natAbs
    · have hn := Int.natAbs_ne_zero.mpr ha
      let m := (B-1).natAbs.factorization p.val
      have hm : 3 ≤ m := (p.property.pow_dvd_iff_le_factorization hn).mp
        (hg _ (Nat.mem_primeFactors.mpr ⟨p.property,hd,hn⟩))
      have ge : 3 ≤ ((B-1).natAbs.factorization p.val:ℝ) := by exact_mod_cast hm
      obtain ⟨f,hc⟩ := OcticInput.select ge (OcticInput.prod (map_sq σ hx) ha)
      simp only [shift,ite_eq_left hp,mul_one] at hc
      obtain ⟨d,ad,dt⟩ := gain h hx ha hp σ f m hm rfl hc
      have hy : (-X)^2=(B:Qbar) := by rw [neg_sq,hx]
      obtain ⟨t,at',tt⟩ := gain h' hy ha hp σ (!f) m hm rfl
        (by rw [map_neg,negflag];exact hc.neg)
      refine ⟨fun i => if i.1 then d i.2 else t i.2,?_,?_⟩
      · rintro ⟨b,i⟩
        cases b
        · exact at' i
        · exact ad i
      · rw [Fintype.sum_prod_type,Fintype.sum_bool]
        have e : (B-1).natAbs.factorization 2 = m := by unfold m; rw [hp]
        simp only [Bool.false_eq_true,ite_false,ite_true,rate,OcticScore.rate,
          ite_eq_left hp,ite_eq_right (by omega : p.val≠3),mul_one,sub_zero,e]
        exact (joined f m hm).trans (add_le_add dt tt)
    · have e : (B-1).natAbs.factorization 2 = 0 := by
        rw [← hp];exact Nat.factorization_eq_zero_of_not_dvd hd
      simpa [rate,e,saved] using OcticScore.allScores h h' hx hb ha hf hg p σ
  simpa [rate,hp] using OcticScore.allScores h h' hx hb ha hf hg p σ

end
end OcticBinary
#print axioms OcticBinary.numeric
#print axioms OcticBinary.scores
#print axioms OcticBinary.price
