import FullCred
import FullInvert
import FullDepth
import SieveGain

namespace Full366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open Factor366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {p : Nat.Primes} {n : ℕ} {Y w : PadicAlgCl p.val} {q g : ℝ}

/-- The quartic equation forces a unit at the binary prime. -/
private theorem binary_unit (hp : p.val=2) (hy : JExact (Y+1) 0 (-1/2))
    (eq : w^4-8*Y*w^3+18*w^2-27=0) : VExact p.val w 0 := by
  have h2 : VExact p.val (2:PadicAlgCl p.val) 1 := by
    simpa only [ite_eq_left hp] using (VExact.two (p:=p.val))
  have hc : VExact p.val (8*(Y+1)) 3 := by
    have h := (h2.pow 3).mul hy.val
    norm_num at h
    exact h
  have h3 : VExact p.val (3:PadicAlgCl p.val) 0 := by
    simpa only [ite_eq_right (show p.val ≠ 3 by omega), Nat.cast_ofNat] using
      (VExact.prime (p:=p.val) Nat.prime_three)
  have r : (w-1)*(w+3)^3=8*(Y+1)*w^3 := by linear_combination eq
  have wn : w ≠ 0 := by intro h; rw [h] at eq; norm_num at eq
  obtain ⟨m,hm⟩ := VExact.exists (p:=p.val) wn
  by_cases h0 : m = 0
  · rwa [h0] at hm
  have h := (hm.sub_of_ne VExact.one h0).mul ((hm.add_of_ne h3 h0).pow 3)
  rw [r] at h
  have z := h.unique (hc.mul (hm.pow 3))
  push_cast at z
  rcases min_choice m 0 with e|e <;> rw [e] at z
  · have := min_le_right m (0:ℝ)
    rw [e] at this
    linarith
  · have := min_le_left m (0:ℝ)
    rw [e] at this
    linarith

/-- Every admissible binary flag on the quartic has gain at most minus one. -/
theorem binary (hp : p.val=2) (hn : 0<n) (h4 : 4 ∣ n)
    (hsq : Y^2=-(n:PadicAlgCl p.val)) (eq : w^4-8*Y*w^3+18*w^2-27=0)
    (hq : 1<q) (hr : Ready hex p q w g) : VExact p.val w 0 ∧ g ≤ -1 := by
  have hu := binary_shift hp hn h4 hsq
  have hw := binary_unit hp hu eq
  refine ⟨hw, ?_⟩
  have h1 : w ≠ 1 := by
    intro h
    rw [h] at eq
    exact hu.val.ne (by linear_combination (-1/8)*eq)
  have h2 : w ≠ -1 := by
    intro h
    rw [h] at eq
    have hm := binary_shift hp hn h4 (Y:=-Y) (by rwa [neg_sq])
    exact hm.val.ne (by linear_combination (-1/8)*eq)
  obtain ⟨ω,hω⟩ := hex.exists_root (PadicAlgCl p.val)
  obtain ⟨z,he⟩ := IsAlgClosed.exists_pow_nat_eq w (show 0<3 by decide)
  have hz : VExact p.val z 0 := by
    have h : VExact p.val (z^3) 0 := he.symm ▸ hw
    simpa using h.of_pow (by decide)
  obtain ⟨hc,F,hfit,hcred,_⟩ := hr hq ω z hω he hw.ne h1 h2
  have hv : hex.vd p.val = 0 := by norm_num [vd,wild,Shape.n,hp]
  rw [hv,zero_mul] at hc
  have hg : g * log p.val ≤ F.d := by
    linarith only [hc, cred_le hcred]
  have hl := log_prime_pos p.val
  have hs := hfit.2.mono (div_nonneg F.c_nonneg hl.le)
    ((min_le_right 0 g).trans ((le_div_iff₀ hl).mpr hg))
  have hj := invert hω hz le_rfl (min_le_left 0 g) F hfit.1 hs
  rw [hv,neg_zero,min_eq_left (min_le_left 0 g),sub_zero] at hj
  have hw' : JExact w 0 (min 0 g) := by
    have h := (hj.mono (show (0:ℝ)-(-min 0 g) ≤ min 0 g by linarith)).pow_loss 3
    simpa [he] using h
  exact (min_le_iff.mp (binary_cap hp hn h4 hsq eq hw')).resolve_left (by norm_num)

end
end Full366

#print axioms Full366.binary
