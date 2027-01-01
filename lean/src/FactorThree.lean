import FactorInactive
import FactorDeep
import FactorThin
import FactorFour

namespace Factor366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w Y : PadicAlgCl p.val} {d t q g : ℝ} {b : ℕ}

def slope (n : ℕ) : ℝ := if n%9=4 ∨ 27 ∣ n then 1/3 else 2/3

theorem ternary_max (hp : p.val=3) (hn : 0<b) (hf : Nat.Full 2 b)
    (ha : ¬3 ∣ b+1) (hsq : Y^2 = -(b:PadicAlgCl p.val))
    (eq : w^4-8*Y*w^3+18*w^2-27=0) (hw : VExact p.val w t)
    (hg : hex.Local p q w g) : g ≤ -1/2-slope b * t := by
  have haz : ¬p.val ∣ b+1 := by rwa [hp]
  obtain ⟨D,hj,up⟩ := inactive (by omega) hn hf haz hsq eq hw hg
  have alt := away_inputs hn hf haz hsq
  simp only [shift,ite_eq_right (by omega : p.val≠2),neg_zero] at alt
  obtain ⟨hy,hu⟩ := alt
  have y0 : JBound Y 0 0 := hy.elim (fun h => h.mono (by norm_num) le_rfl) (fun h => h.bound)
  obtain ⟨_,lo,hi⟩ := unmarked_jet hp hw y0 hu eq
  have sec := up.trans (min_le_right _ _)
  norm_num [hp,vd,wild,Shape.n,abs_of_nonneg lo] at sec
  by_cases h : 3 ∣ b
  · have h9 : 9 ∣ b := hf 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h,hn.ne'⟩)
    have h2 : VExact p.val ((2:ℕ):PadicAlgCl p.val) 0 :=
      (unit_of_nat (p:=p) (a:=2) (by rw [hp]; decide)).val
    have bx := intVal p (B:=-(b:ℤ)) (by omega)
    rw [Int.cast_neg,Int.cast_natCast,← hsq,Int.natAbs_neg,Int.natAbs_natCast] at bx
    have y := bx.of_pow h2
    push_cast at y
    have m : (2:ℝ) ≤ b.factorization p.val := by
      exact_mod_cast (show 2 ≤ b.factorization p.val by
        rw [hp]; exact (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mp h9)
    have k := (JBound.natCast (p:=p.val) 8).val.mul (y.val.bound.mono (show (1:ℝ) ≤ _ by linarith))
    norm_num at k
    have v := unmarked_val (w:=w) hp k.neg (by linear_combination eq)
    have e := hw.unique v
    subst t
    by_cases h27 : 27 ∣ b
    · have m3 : (3:ℝ) ≤ b.factorization p.val := by
        exact_mod_cast (show 3 ≤ b.factorization p.val by
          rw [hp]; exact (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mp h27)
      have z := deep_three hp (y.bound.mono (by linarith) (by linarith)) hj eq
      rw [slope,ite_eq_left (Or.inr h27)]
      linarith
    · have z := deep_two hp h9 h27 hsq hj eq
      rw [slope,ite_eq_right (by omega : ¬(b%9=4 ∨ 27 ∣ b))]
      linarith
  have hm : b%3=1 := by omega
  have h1 : JExact ((b:PadicAlgCl p.val)+1) 0 0 := by simpa using unit_of_nat haz
  have y : JExact Y 0 0 := by
    have k := (unit_of_nat (p:=p) (a:=b) (by rwa [hp])).neg
    rw [← hsq] at k
    have h2 : VExact p.val ((2:ℕ):PadicAlgCl p.val) 0 :=
      (unit_of_nat (p:=p) (a:=2) (by rw [hp]; decide)).val
    simpa using (k.mono (show (0:ℝ)-0 ≤ 0 by norm_num)).of_pow h2
  rcases dichotomy hp hw y.val lo hi eq with e|e
  · rw [e,mul_zero,sub_zero]
    have h0 := up.trans (min_le_left _ _)
    norm_num [hp,vd,wild,Shape.n] at h0
    linarith
  subst t
  by_cases h4 : b%9=4
  · have z := four hp h4 h1 y hsq hj eq
    rw [slope,ite_eq_left (Or.inl h4)]
    linarith
  have z := thin hp (by omega) h1 y hsq hj eq
  rw [slope,ite_eq_right (by omega : ¬(b%9=4 ∨ 27 ∣ b))]
  linarith

end
end Factor366
#print axioms Factor366.ternary_max
