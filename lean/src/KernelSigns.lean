import KernelReciprocity

namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {p r v t : ℕ}

theorem sign_odd [Fact r.Prime] (hne : r≠3) (hd : r ∣ v)
    (eq : (4*v+1)^2+(4*v+1)+1=p^3*t^2) :
    legendreSym r p = legendreSym r (3:ℕ) := by
  have h : (3:ZMod r) ≠ 0 := by exact_mod_cast ZMod.prime_ne_zero r 3 hne
  have cast := congrArg (fun x : ℕ => (x : ZMod r)) eq
  push_cast at cast
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd] at cast
  have e : (3:ZMod r) = (p:ZMod r)*((p:ZMod r)*t)^2 := by linear_combination cast
  have nz : (p:ZMod r)*t ≠ 0 := by
    intro h'
    rw [h',zero_pow (by decide),mul_zero] at e
    exact h e
  unfold legendreSym
  push_cast
  rw [e,map_mul,map_pow,quadraticChar_sq_one nz,mul_one]

theorem sign_eq [Fact p.Prime] (h12 : p%12=7) (hv : v%3=1)
    (eq : (4*v+1)^2+(4*v+1)+1=p^3*t^2)
    (r : ℕ) (hr : r ∈ v.primeFactors) :
    legendreSym p r = legendreSym 3 r := by
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have : Fact r.Prime := ⟨hpr⟩
  by_cases h : r=2
  · subst r
    have e : p%8=3 := by
      have hh := congrArg (· % 8) eq
      rw [Nat.add_mod,Nat.add_mod ((4*v+1)^2),Nat.pow_mod (4*v+1),
        show (4*v+1)%8=1 by omega,Nat.mul_mod,Nat.pow_mod p,Nat.pow_mod t] at hh
      have ht : t%8 < 8 := Nat.mod_lt _ (by decide)
      have h8 : p%8=3 ∨ p%8=7 := by omega
      rcases h8 with h8|h8
      · exact h8
      · rw [h8] at hh
        interval_cases (t%8) <;> norm_num at hh
    have neg (q : ℕ) [Fact q.Prime] (hq : q%8=3) : legendreSym q (2:ℕ) = -1 := by
      apply (legendreSym.eq_neg_one_iff' q).mpr
      rw [Nat.cast_ofNat,ZMod.exists_sq_eq_two_iff (by omega : q≠2)]
      omega
    exact (neg p e).trans (neg 3 rfl).symm
  have hr3 : r≠3 := by intro h'; subst r; omega
  have hmod : r%4=1 ∨ r%4=3 := by have := hpr.eq_two_or_odd; omega
  rcases hmod with h4|h4
  · rw [legendreSym.quadratic_reciprocity_one_mod_four h4 (by omega : p≠2),
      legendreSym.quadratic_reciprocity_one_mod_four h4 (by decide : 3≠2)]
    exact sign_odd hr3 hd eq
  · rw [legendreSym.quadratic_reciprocity_three_mod_four h4 (by omega : p%4=3),
      legendreSym.quadratic_reciprocity_three_mod_four h4 (by decide : 3%4=3)]
    exact congrArg Neg.neg (sign_odd hr3 hd eq)

theorem total_eq [Fact p.Prime] (h12 : p%12=7) (hv : v%3=1)
    (eq : (4*v+1)^2+(4*v+1)+1=p^3*t^2) : legendreSym p v = 1 := by
  have cast := congrArg (fun x : ℕ => (x : ℤ))
    (Nat.prod_primeFactors_pow_factorization (show v≠0 by omega))
  push_cast at cast
  have all : legendreSym p v = legendreSym 3 v := by
    change (legendreSym.hom p) (v:ℤ) = (legendreSym.hom 3) (v:ℤ)
    rw [cast,map_prod,map_prod]
    apply Finset.prod_congr rfl
    intro r hr
    rw [map_pow,map_pow]
    exact congrArg (· ^ v.factorization r) (sign_eq h12 hv eq r hr)
  rw [all,legendreSym]
  push_cast
  rw [← ZMod.natCast_mod v 3,hv,Nat.cast_one,map_one]

end Kernel366
#print axioms Kernel366.sign_odd
#print axioms Kernel366.sign_eq
#print axioms Kernel366.total_eq
