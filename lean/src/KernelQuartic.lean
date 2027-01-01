import KernelReciprocity

namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 1100000

/-- If the odd-exponent kernel away from 3 is prime, then in the shared
    case with odd u the residue −3 must itself be a fourth power. -/
theorem quartic {u n p t : ℕ} (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (hu : u%2=1) (hp : Nat.Prime p) (eq : u^2+u+1=3*p^3*t^2) :
    p%12=1 ∧ ∃ x : ZMod p, x^4 = -3 := by
  have h4 := odd_root hn hf he hu
  have h3 : p%3=1 := by
    have pd : p ∣ u^2+u+1 := by
      rw [eq]
      exact dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self p (by decide : 3 ≠ 0)) 3) _
    have ne : p≠3 := by
      intro h
      subst p
      have h9 : 3^2 ∣ u^2+u+1 := by
        rw [eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (pow_dvd_pow 3 (by decide : 2 ≤ 3)) 3) _
      have ht := (Nat.prime_three.pow_dvd_iff_le_factorization
        (show u^2+u+1≠0 by omega)).mp h9
      have := Odd366.three_le_one u
      omega
    exact (Factor366.primitive (Odd366.root_gt hn he) hp ne pd).2
  have roots (r : ℕ) (hr : r ∈ p.primeFactors) : r%3=1 := by
    rw [hp.primeFactors,Finset.mem_singleton] at hr
    exact hr.symm ▸ h3
  have h12 : p%12=1 := (twelve hn hf he hu (.inr rfl) hp.squarefree roots eq).resolve_left
    (by simp) |>.2
  refine ⟨h12,?_⟩
  have hu' := Odd366.root_gt hn he
  obtain ⟨v, h, hv⟩ : ∃ v : ℕ, u=4*v+1 ∧ v≠0 := ⟨u/4, by omega, by omega⟩
  have hq : (4*v+1)^2+(4*v+1)+1=3*p^3*t^2 := h ▸ eq
  obtain ⟨z,hz⟩ := pred_square hp h12 hv hq
  have e : (u:ZMod p) = 4*(z*z)+1 := by rw [h]; push_cast; rw [hz]
  have cast := congrArg (fun a : ℕ => (a : ZMod p)) eq
  push_cast at cast
  rw [ZMod.natCast_self] at cast
  have zer : (u:ZMod p)^2+u+1=0 := by simpa using cast
  have cube : (u:ZMod p)^3=1 := by linear_combination ((u:ZMod p)-1)*zer
  have sq : (2*z)^4= -3*(u:ZMod p) := by
    rw [e] at zer ⊢
    linear_combination zer
  refine ⟨2*z*(u:ZMod p)^2,?_⟩
  rw [mul_pow,sq]
  calc
    _ = -3*((u:ZMod p)^3)^3 := by ring
    _ = _ := by rw [cube];ring

end Kernel366
#print axioms Kernel366.quartic
