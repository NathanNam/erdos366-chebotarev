import KernelShape

namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {n u c d t : ℕ}

theorem six (hs : Squarefree d) (h : ∀ p ∈ d.primeFactors, p%3=1) :
    d % 6 = 1 := by
  have h6 (p : ℕ) (hp : p ∈ d.primeFactors) : p%6=1 := by
    have h3 := h p hp
    have h2 := (Nat.mem_primeFactors.mp hp).1.eq_two_or_odd
    omega
  calc
    d%6 = (∏ p ∈ d.primeFactors, p)%6 :=
      congrArg (· % 6) (Nat.prod_primeFactors_of_squarefree hs).symm
    _ = (∏ p ∈ d.primeFactors, p%6)%6 := Finset.prod_nat_mod _ _ _
    _ = (∏ _p ∈ d.primeFactors, 1)%6 :=
      congrArg (· % 6) (Finset.prod_congr rfl h6)
    _ = 1 := by simp

theorem lower (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (hc : c=1 ∨ c=3) (hs : Squarefree d) (h : ∀ p ∈ d.primeFactors, p%3=1)
    (eq : u^2+u+1=c*d^3*t^2) : 7 ≤ d ∧ d % 6 = 1 := by
  have h6 := six hs h
  refine ⟨?_,h6⟩
  by_contra! hlt
  have hd : d=1 := by omega
  obtain ⟨hsq,hth⟩ := Odd366.no_power hn hf he 2 t (by decide)
  rcases hc with rfl|rfl
  · exact hsq (by simpa [hd] using eq)
  · exact hth (by simpa [hd] using eq)

theorem odd_root (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (hu : u%2=1) : u%4=1 := by
  have h2 : 2 ∣ n := by
    have ht := congrArg (· % 2) he
    rw [Nat.pow_mod u,hu] at ht
    norm_num at ht
    omega
  have h4 := hf 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.ne'⟩)
  have hh := congrArg (· % 4) he
  rw [Nat.pow_mod u,Nat.add_mod n,Nat.mod_eq_zero_of_dvd (show 4 ∣ n from h4)] at hh
  have : u%4=1 ∨ u%4=3 := by omega
  rcases this with h|h
  · exact h
  · rw [h] at hh
    norm_num at hh

theorem twelve (hn : 0<n) (hf : Nat.Full 2 n) (he : n+1=u^3)
    (hu : u%2=1) (hc : c=1 ∨ c=3) (hs : Squarefree d)
    (h : ∀ p ∈ d.primeFactors, p%3=1) (eq : u^2+u+1=c*d^3*t^2) :
    (c=1 ∧ d%12=7) ∨ (c=3 ∧ d%12=1) := by
  have h6 := six hs h
  have h4 := odd_root hn hf he hu
  have hh := congrArg (· % 4) eq
  rw [Nat.add_mod,Nat.add_mod (u^2),Nat.pow_mod u,h4,Nat.mul_mod,
    Nat.mul_mod c,Nat.pow_mod d,Nat.pow_mod t] at hh
  have ht : t%4 < 4 := Nat.mod_lt _ (by decide)
  have hd : d%4=1 ∨ d%4=3 := by omega
  rcases hc with rfl|rfl <;> rcases hd with h|h <;> rw [h] at hh <;>
    interval_cases (t%4) <;> norm_num at hh <;> omega

end Kernel366
#print axioms Kernel366.six
#print axioms Kernel366.lower
#print axioms Kernel366.twelve
