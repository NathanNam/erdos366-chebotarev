import FactorShift

namespace Factor366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w Y : PadicAlgCl p.val} {d t q g : ℝ} {b : ℕ}

theorem no_flag {s C : PadicAlgCl p.val} (hs : VExact p.val s 0)
    (hc : VExact p.val C 0) (eq : (w-s)*(w+3*s)^3=C*w^3)
    (hv : VBound p.val (w-s) t) : t ≤ 0 := by
  by_contra! l
  have hw := hs.add_of_lt hv l
  rw [add_sub_cancel] at hw
  have h3 := (JBound.natCast (p:=p.val) 3).val
  push_cast at h3
  have h := hw.bound.add ((h3.mul hs.bound).mono (by norm_num))
  have x := hv.mul (h.pow 3)
  rw [eq] at x
  have y := (hc.mul (hw.pow 3)).bound_iff.mp x
  norm_num at y
  linarith

theorem away_inputs (hn : 0<b) (hf : Nat.Full 2 b) (ha : ¬p.val ∣ b+1)
    (hsq : Y^2 = -(b:PadicAlgCl p.val)) :
    (JBound Y 1 (-shift p) ∨ JExact Y 0 (-shift p)) ∧
      VExact p.val (Y+1) 0 ∧ VExact p.val (Y-1) 0 := by
  apply OcticInput.away (B:=-(b:ℤ)) (by simpa) (by omega) (by simpa using hf)
  have x : (Y+1)*(Y-1) = -(((b+1:ℕ)):PadicAlgCl p.val) := by
    push_cast; linear_combination hsq
  rw [x]
  exact (unit_of_nat ha).neg.val

theorem inactive (h2 : p.val≠2) (hn : 0<b) (hf : Nat.Full 2 b)
    (ha : ¬p.val ∣ b+1) (hsq : Y^2 = -(b:PadicAlgCl p.val))
    (eq : w^4-8*Y*w^3+18*w^2-27=0) (hw : VExact p.val w t)
    (hg : hex.Local p q w g) :
    ∃ D : ℝ, JExact w t (t-D) ∧ g ≤ min (-hex.vd p.val)
        (hex.vd p.val - hex.wild p.val - D + |t|/hex.n) := by
  obtain ⟨hj,hu⟩ := away_inputs hn hf ha hsq
  have ht (f : Bool) {m : ℝ} (h : JBound (w-ε f) m (m-1)) :
      ¬ hex.vd p.val < m - hex.wild p.val := by
    have u := (awayCoeff hj hu f).val
    simp only [shift,ite_eq_right h2,mul_zero] at u
    have e : (w-ε f)*(w+3*ε f)^3=8*(Y+ε f)*w^3 := by
      cases f <;> simp [ε] <;> linear_combination eq
    have z := no_flag (eps_jet p f).val u e h.val
    by_cases h3 : p.val=3 <;> norm_num [vd,wild,Shape.n,h3] <;> linarith
  cases hg with
  | @inactive m D h _ hg =>
    rw [hw.unique h.val]
    exact ⟨D,h,hg⟩
  | active f c d h hm => exact False.elim (ht f h hm)
  | light f h hm => exact False.elim (ht f h hm)

theorem ordinary_max (hp : 3<p.val) (hn : 0<b) (hf : Nat.Full 2 b)
    (ha : ¬p.val ∣ b+1) (hsq : Y^2 = -(b:PadicAlgCl p.val))
    (eq : w^4-8*Y*w^3+18*w^2-27=0)
    (hg : hex.Local p q w g) : g ≤ 0 := by
  obtain ⟨v,hv⟩ := VExact.exists (p:=p.val) (show w≠0 by intro e; rw [e] at eq; norm_num at eq)
  obtain ⟨D,_,h⟩ := inactive (by omega) hn hf ha hsq eq hv hg
  simpa [vd,wild,Shape.n,show p.val≠3 by omega] using h.trans (min_le_left _ _)

end
end Factor366
#print axioms Factor366.no_flag
#print axioms Factor366.away_inputs
#print axioms Factor366.inactive
#print axioms Factor366.ordinary_max
