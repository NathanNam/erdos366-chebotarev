import KernelSigns

namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The orbit selected by an odd cube root congruent to 2 modulo 3
    is the one for which the difference from 1 is a quadratic residue. -/
theorem orient {u n p t : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (hu : u%2=1) (h3 : u%3=2) (hp : Nat.Prime p) (eq : u^2+u+1=p^3*t^2) :
    p%12=7 ∧ IsSquare ((u:ZMod p)-1) ∧ ¬ IsSquare ((u:ZMod p)^2-1) := by
  have : Fact p.Prime := ⟨hp⟩
  have h4 := odd_root hn hf he hu
  have pd : p ∣ u^2+u+1 := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 3 ≠ 0)) _
  have ne : p≠3 := by
    intro h
    subst p
    have h' := Nat.mod_eq_zero_of_dvd pd
    rw [Nat.add_mod,Nat.add_mod (u^2),Nat.pow_mod u,h3] at h'
    norm_num at h'
  have hp3 := (Factor366.primitive (Odd366.root_gt hn he) hp ne pd).2
  have roots (r : ℕ) (hr : r ∈ p.primeFactors) : r%3=1 := by
    rw [hp.primeFactors,Finset.mem_singleton] at hr
    exact hr.symm ▸ hp3
  have h12 : p%12=7 := (twelve hn hf he hu (Or.inl (rfl : (1:ℕ)=1)) hp.squarefree
    roots (by simpa using eq : u^2+u+1=1*p^3*t^2)).resolve_right (by simp) |>.2
  have hu' := Odd366.root_gt hn he
  obtain ⟨v,h,hv⟩ : ∃ v : ℕ, u=4*v+1 ∧ v%3=1 := ⟨u/4, by omega, by omega⟩
  have hq : (4*v+1)^2+(4*v+1)+1=p^3*t^2 := h ▸ eq
  have pos := total_eq h12 hv hq
  have nz : (v:ZMod p) ≠ 0 := by
    intro z
    have h0 := (legendreSym.eq_zero_iff p v).mpr (by simpa using z)
    omega
  obtain ⟨z,hz⟩ := (legendreSym.eq_one_iff' p nz).mp pos
  have sq : IsSquare ((u:ZMod p)-1) := by
    refine ⟨2*z,?_⟩
    rw [h]
    push_cast
    rw [hz]
    ring
  refine ⟨h12,sq,?_⟩
  have no : ¬IsSquare ((3:ℕ):ZMod p) := by
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
      (by omega : p%4=3) (by decide : 3%4=3) ne).not.mpr
    intro bad
    apply bad
    rw [← ZMod.natCast_mod p 3,hp3,Nat.cast_one]
    exact ⟨1,by simp⟩
  have cast := congrArg (fun a : ℕ => (a : ZMod p)) eq
  push_cast at cast
  rw [ZMod.natCast_self] at cast
  have zer : (u:ZMod p)^2+u+1=0 := by simpa using cast
  have prod : ((3:ℕ):ZMod p) = ((u:ZMod p)-1)*((u:ZMod p)^2-1) := by
    push_cast
    linear_combination (2-(u:ZMod p))*zer
  exact fun bad => no (prod.symm ▸ sq.mul bad)

end Kernel366
#print axioms Kernel366.orient
