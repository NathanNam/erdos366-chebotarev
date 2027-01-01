import OcticFiner
import OcticCombined
import Mathlib.Data.Nat.Squarefree

/- Additional gain from every prime p > 3 with order at least four in n+1,
   and a rigidity statement in the upper range of the eight-root comparison. -/
namespace OcticTail
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option exponentiation.threshold 650

def heavy (a : ℕ) : ℕ :=
  ∏ p ∈ a.primeFactors.filter (fun p => 3 < p ∧ 4 ≤ a.factorization p), p^(a.factorization p)

lemma heavyVal (a p : ℕ) : (heavy a).factorization p =
    if p ∈ a.primeFactors ∧ 3 < p ∧ 4 ≤ a.factorization p then a.factorization p else 0 := by
  unfold heavy
  rw [Nat.factorization_prod (fun q h => pow_ne_zero _
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).ne_zero),
    Finsupp.finsetSum_apply]
  have eq := Finset.sum_congr
    (s₁:=a.primeFactors.filter (fun q => 3 < q ∧ 4 ≤ a.factorization q))
    (f:=fun q => (q^(a.factorization q)).factorization p)
    (g:=fun q => if q=p then a.factorization p else 0) rfl
    (fun q h => by
      rw [Nat.factorization_pow,(Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp h).1).factorization,Finsupp.smul_apply,
        Finsupp.single_apply,smul_eq_mul]
      split <;> simp_all only [mul_one,mul_zero])
  simp only [eq,Finset.sum_ite_eq',Finset.mem_filter]

def enhanced (a b : ℕ) (p : Nat.Primes) : ℝ :=
  OcticCombined.rate a b p + 0.0074*(heavy a).factorization p.val

theorem price (a b : ℕ) : HasPrimeSum (enhanced a b)
    (0.10006125*log a-log 2-log 3+
      OcticBinary.saved (a.factorization 2)*log 2 + OcticScore.refund3 a b*log 3 +
      0.0074*log (heavy a)) :=
  (OcticCombined.price a b).add ((HasPrimeSum.factorization _).const_mul _)

def r (b : Bool) : ℝ := if b then 0.58361 else 0.27608

theorem numeric (b : Bool) : 4*r b ≤ score 3.87 (hex.weightLog b) 4 3 := by
  cases b <;> simp [r,score,weightLog] <;> beal_num

variable {p : Nat.Primes} {B : ℤ} {X : Qbar} {w v : Fin 4 → Qbar}

lemma ordinary (h : Factored X w) (hp : 3 < p.val) (σ : Qbar →+* PadicAlgCl p.val)
    (b : Bool) (m : ℕ) (hm : 4 ≤ m)
    (hc : JExact (8*(σ X+ε b)) m ((m:ℝ)-1)) : OcticScore.Gains σ w (m*r b) := by
  have hi : (4:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨a,d,c1,d1,d2,d3,lo⟩ := Three366.benchmark (by norm_num) hi
    le_rfl (by norm_num) (by norm_num) (by norm_num) (numeric b)
  obtain ⟨f,fl,ft⟩ := Ordinary366.benchmark hp b (by linarith : (3:ℝ) ≤ m)
    hc (fun i => σ (w i)) (h.eq_flag σ b) (h.exact_flag σ b hc.val) c1 d1 d2 d3 lo
  exact ⟨f,fl,ft.ge⟩

theorem scores (h : Factored X w) (h' : Factored (-X) v)
    (hx : X^2=(B:Qbar)) (hb : B ≠ 0) (ha : B-1 ≠ 0)
    (hf : Nat.Full 2 B.natAbs) (hg : Nat.Full 3 (B-1).natAbs) :
    Scores w v 3.87 (enhanced (B-1).natAbs B.natAbs) := by
  intro p σ
  rw [enhanced,heavyVal]
  split
  next hh =>
    obtain ⟨_,hp,hm⟩ := hh
    have high : (4:ℝ) ≤ (B-1).natAbs.factorization p.val := by exact_mod_cast hm
    obtain ⟨f,hc⟩ := OcticInput.select (by linarith) (OcticInput.prod (map_sq σ hx) ha)
    have hp2 : p.val ≠ 2 := by omega
    have hp3 : p.val ≠ 3 := by omega
    simp only [shift,ite_eq_right hp2,mul_zero,add_zero] at hc
    obtain ⟨d,ad,dt⟩ := ordinary h hp σ f _ hm hc
    obtain ⟨t,at',tt⟩ := ordinary h' hp σ (!f) _ hm
      (by rw [map_neg,negflag];exact hc.neg)
    refine ⟨fun i => if i.1 then d i.2 else t i.2,?_,?_⟩
    · rintro ⟨b,i⟩
      cases b
      · exact at' i
      · exact ad i
    · rw [Fintype.sum_prod_type,Fintype.sum_bool]
      simp only [Bool.false_eq_true,ite_false,ite_true,OcticCombined.rate,OcticBinary.rate,
        OcticScore.rate,ite_eq_right hp2,ite_eq_right hp3,mul_zero,add_zero,sub_zero]
      cases f <;> simp only [r,ite_true,ite_false,Bool.false_eq_true,
        Bool.not_true,Bool.not_false] at dt tt <;> linarith only [dt,tt]
  next =>
    rw [Nat.cast_zero,mul_zero,add_zero]
    exact OcticCombined.scores h h' hx hb ha hf hg p σ

theorem weighted {n : ℕ} (hn : 2^182 ≤ n)
    (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) :
    (0.10006125-1/12) * log (↑(n+1:ℕ)) + OcticBinary.saved ((n+1).factorization 2) * log 2 +
      OcticScore.refund3 (n+1) n * log 3 + 0.0074*log (heavy (n+1)) < 5.28323 := by
  let B := -(n:ℤ)
  have eb : B.natAbs = n := by simp [B]
  have ea : (B-1).natAbs = n+1 := by unfold B; omega
  have big : 2^182 ≤ B.natAbs := eb.symm ▸ hn
  have a := OcticGlobal.assembled Consecutive366.comparison big
    (by norm_num : (1:ℝ)<3.87) (price (B-1).natAbs B.natAbs)
    (fun _ _ _ hx h h' => scores h h' hx (by omega) (by omega)
      (eb.symm ▸ hf) (ea.symm ▸ hg))
  rw [ea,eb] at a
  have u := log_le_log (by exact_mod_cast (by omega : 0<n) : (0:ℝ)< n)
    (by exact_mod_cast Nat.le_succ n : (n:ℝ) ≤ ↑(n+1:ℕ))
  linarith only [a,u,OcticScore.sharper_cost]


theorem cutoff {n p : ℕ} (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (hp : p.Prime) (bigp : 3 < p) (he : 4 ≤ (n+1).factorization p) :
    n+1 < 2^452 := by
  by_contra! high
  have pay := weighted (by omega) hf hg
  have hn : 0 < n+1 := Nat.succ_pos _
  have d4 := (hp.pow_dvd_iff_le_factorization hn.ne').mpr he
  have mem := Nat.mem_primeFactors.mpr ⟨hp,dvd_trans (dvd_pow_self p (by decide : 4 ≠ 0)) d4,hn.ne'⟩
  have pos : 0 < heavy (n+1) :=
    Finset.prod_pos fun r h => pow_pos (Nat.prime_of_mem_primeFactors
      (Finset.mem_filter.mp h).1).pos _
  have big : 5 ≤ p := by
    have : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
    omega
  have high4 : 4 ≤ (heavy (n+1)).factorization p := by
    rwa [heavyVal,ite_eq_left (show p ∈ (n+1).primeFactors ∧ 3<p ∧
      4≤(n+1).factorization p from ⟨mem,bigp,he⟩)]
  have lb : 5^4 ≤ heavy (n+1) := (Nat.pow_le_pow_left big 4).trans
    (Nat.le_of_dvd pos ((hp.pow_dvd_iff_le_factorization pos.ne').mpr high4))
  have logs := log_le_log (by positivity : (0:ℝ)<5^4)
    (by exact_mod_cast lb : (5:ℝ)^4 ≤ heavy (n+1))
  have lo := log_le_log (by positivity : (0:ℝ)<2^452)
    (by exact_mod_cast high : (2:ℝ)^452 ≤ ↑(n+1:ℕ))
  rw [log_pow,Nat.cast_ofNat] at lo logs
  have x := mul_nonneg (OcticCombined.saved_nonneg ((n+1).factorization 2))
    (by positivity : 0 ≤ log 2)
  have y := mul_nonneg (OcticCombined.refund_nonneg (n+1) n) (by positivity : 0 ≤ log 3)
  have l5 : (1.609:ℝ) ≤ log 5 := by beal_num
  linarith only [pay,logs,lo,x,y,log_two_gt_d9,l5]

theorem primes {n : ℕ} (hn : 0 < n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (high : 2^452 ≤ n+1) :
    n.factorization 3 ≤ 2 ∧ ∀ p ∈ (n+1).primeFactors, 3 < p ∧ (n+1).factorization p=3 := by
  have no2 : ¬2 ∣ n+1 := by
    intro h
    have odd : Odd n := by refine ⟨n/2,?_⟩;omega
    have z := OcticBinary.odd hn hf hg odd
    omega
  have cap := OcticScore.ternary_bound hn hf hg
  have lb : 452 < OcticScore.ternaryBits ((n+1).factorization 3) (n.factorization 3) := by
    by_contra! bad
    exact high.not_gt (lt_of_lt_of_le cap (Nat.pow_le_pow_right (by decide : 0<2) bad))
  have r : (n+1).factorization 3 < 3 ∧ n.factorization 3 ≤ 2 := by
    unfold OcticScore.ternaryBits at lb
    split_ifs at lb <;> omega
  refine ⟨r.2,?_⟩
  intro p hp
  obtain ⟨pr,d,nz⟩ := Nat.mem_primeFactors.mp hp
  have h := (pr.pow_dvd_iff_le_factorization nz).mp (hg _ hp)
  have gt : 3 < p := by
    have hp2 : p ≠ 2 := fun e => no2 (e ▸ d)
    have hp3 : p ≠ 3 := fun e => r.1.not_ge (e ▸ h)
    have low := pr.two_le
    omega
  refine ⟨gt,le_antisymm ?_ h⟩
  by_contra! big
  exact high.not_gt (cutoff hf hg pr gt big)

theorem rigidity {n : ℕ} (hn : 0 < n) (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (high : 2^452 ≤ n+1) :
    n.factorization 3 ≤ 2 ∧ ∃ k : ℕ, n+1=k^3 ∧ Squarefree k ∧ Nat.Coprime k 6 := by
  obtain ⟨t,all⟩ := primes hn hf hg high
  let k := ∏ p ∈ (n+1).primeFactors, p
  have hk : n+1=k^3 := by
    unfold k
    rw [← Finset.prod_pow]
    refine (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero n)).trans
      (Finset.prod_congr rfl ?_)
    intro p hp
    rw [(all p hp).2]
  have pos : 0 < k := Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  have divides : k ∣ n+1 := hk ▸ dvd_pow_self k (by decide : 3≠0)
  have mem (p : ℕ) (pp : p.Prime) (pd : p ∣ k) : p ∈ (n+1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pp,dvd_trans pd divides,Nat.succ_ne_zero n⟩
  refine ⟨t,k,hk,?_,?_⟩
  · apply Nat.squarefree_of_factorization_le_one pos.ne'
    intro p
    by_cases hd : p ∣ k
    · by_cases pp : p.Prime
      · have e := (all p (mem p pp hd)).2
        rw [hk,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at e
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime k pp]
        omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      omega
  · have c2 : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => (by decide : ¬3<2) (all 2 (mem 2 Nat.prime_two h)).1)
    have c3 : Nat.Coprime 3 k := Nat.prime_three.coprime_iff_not_dvd.mpr
      (fun h => (by decide : ¬3<3) (all 3 (mem 3 Nat.prime_three h)).1)
    exact (c2.mul_left c3).symm

end
end OcticTail

#print axioms OcticTail.scores
#print axioms OcticTail.weighted
#print axioms OcticTail.cutoff
#print axioms OcticTail.primes
#print axioms OcticTail.rigidity
