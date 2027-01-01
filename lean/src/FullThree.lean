import FullPow
import FullObstruction
import FullDepth
import SieveGain

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal Factor366
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w z Y ω : PadicAlgCl p.val} {d t q g : ℝ} {n : ℕ}

theorem ternary (hp : p.val=3) (hn : 0<n) (hf : Nat.Full 2 n)
    (ha : ¬3 ∣ n+1) (hsq : Y^2=-(n:PadicAlgCl p.val))
    (eq : w^4-8*Y*w^3+18*w^2-27=0) (hw : VExact p.val w t)
    (hq : 1<q) (hr : Ready hex p q w g) : g ≤ -1/2-Factor366.slope n*t := by
  have alt := away_inputs hn hf (p:=p) (by rwa [hp]) hsq
  simp only [shift,ite_eq_right (by omega : p.val≠2),neg_zero] at alt
  obtain ⟨hy,hu⟩ := alt
  have y0 : JBound Y 0 0 := hy.elim (fun h => h.mono (by norm_num) le_rfl) (fun h => h.bound)
  obtain ⟨hj,lo,_⟩ := unmarked_jet hp hw y0 hu eq
  have h1 : w ≠ 1 := by
    rintro rfl
    exact hu.1.ne (by linear_combination (-1/8)*eq)
  have h2 : w ≠ -1 := by
    intro e
    rw [e] at eq
    exact hu.2.ne (by linear_combination (1/8)*eq)
  obtain ⟨ω,hω⟩ := hex.exists_root (PadicAlgCl p.val)
  obtain ⟨z,he⟩ := IsAlgClosed.exists_pow_nat_eq w (show 0<3 by decide)
  have hz : VExact p.val z (t/3) := by
    have h : VExact p.val (z^3) t := he.symm ▸ hw
    simpa using h.of_pow (by decide)
  have hwit : hex.Witness hq ω z g := by
    have h := hr hq ω z hω he hw.ne h1 h2
    change hex.Witness hq ω z g
    unfold Witness
    rw [show z^hex.n=w from he]
    exact h
  rcases lo.eq_or_lt with h0|ht
  · subst t
    rw [zero_div] at hz
    obtain ⟨k,hk⟩ := integer_offset hp ha hj y0 hsq eq
    rw [← he] at hk
    have ha' := unit_A hp hz (root_near hp hz hk)
    obtain ⟨F,hne,hs⟩ := slope_bound (p:=p) hwit (corr_zero hω hz.bound ha')
    rw [mul_zero,sub_zero]
    exact unit_cap hp hω hz hk F hne hs
  · have ha' : VExact p.val (1-z) 0 := by
      simpa only [sub_eq_add_neg] using VExact.one.add_of_lt hz.bound.neg (by linarith : 0<t/3)
    obtain ⟨F,hne,hs⟩ := slope_bound (p:=p) hwit
      (corr_zero hω (hz.bound.mono (by linarith)) ha')
    have hj' := forward hp lo hz hω F hne hs
    rw [he] at hj'
    exact depth_cap hp hn hf ha hsq eq hj' ht

end
end Full366
#print axioms Full366.ternary
