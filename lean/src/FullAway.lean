import FactorEnd
import SieveGain

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Shape OcticInput QuarticGlobal
set_option autoImplicit false

/-- Away from the successor, every ordinary root is a unit and avoids both marks. -/
theorem ordinary {p : Nat.Primes} {n : ℕ} {Y w : PadicAlgCl p.val} (hp : 3<p.val)
    (hn : 0<n) (hf : Nat.Full 2 n) (ha : ¬p.val ∣ n+1)
    (hsq : Y^2=-(n:PadicAlgCl p.val)) (eq : w^4-8*Y*w^3+18*w^2-27=0) :
    VExact p.val w 0 ∧ ‖w-1‖=1 ∧ ‖w+1‖=1 := by
  obtain ⟨hj,hu⟩ := Factor366.away_inputs hn hf ha hsq
  have both (f : Bool) : VExact p.val w 0 ∧ ‖w-ε f‖=1 := by
    have u := (awayCoeff hj hu f).val
    simp only [shift,ite_eq_right (show p.val≠2 by omega),mul_zero] at u
    have e : (w-ε f)*(w+3*ε f)^3=8*(Y+ε f)*w^3 := by
      cases f <;> simp [ε] <;> linear_combination eq
    have hw := Ordinary366.unit hp le_rfl (eps_jet p f) u e
    have hne := mul_ne_zero u.ne (pow_ne_zero 3 hw.ne)
    rw [← e] at hne
    obtain ⟨t,ht⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul hne)
    have tl := ht.bound_iff.mp (hw.bound.sub (eps_jet p f).val.bound)
    have tu := Factor366.no_flag (eps_jet p f).val u e ht.bound
    rw [le_antisymm tu tl] at ht
    exact ⟨hw, by simpa [VExact] using ht⟩
  exact ⟨(both true).1, (both true).2, by simpa [ε] using (both false).2⟩

/-- The last clause of the witness excludes a positive gain at an unmarked unit. -/
theorem tame_cap {p : Nat.Primes} {w : PadicAlgCl p.val} {q g : ℝ}
    (hp : 3<p.val) (hq : 1<q) (h : VExact p.val w 0 ∧ ‖w-1‖=1 ∧ ‖w+1‖=1)
    (hr : Ready hex p q w g) : g ≤ 0 := by
  obtain ⟨ω,hω⟩ := hex.exists_root (PadicAlgCl p.val)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq w hex.n_pos
  have h1 : w ≠ 1 := by
    intro e
    simpa [e] using h.2.1
  have h2 : w ≠ -1 := by
    intro e
    simpa [e] using h.2.2
  obtain ⟨_,F,_,_,_,hl⟩ := hr hq ω z hω hz h.1.ne h1 h2
  exact (hl (by change p.val ≠ 3; omega) h.2.1 h.2.2).1

end Full366

#print axioms Full366.ordinary
#print axioms Full366.tame_cap
