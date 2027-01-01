import KernelResidue
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {p r t v : ℕ}

/-- If u is 1 modulo 8 then the cubic kernel of (u²+u+1)/3 is also 1 modulo 8. -/
theorem eight {u : ℕ} (hu : u%8=1) (eq : u^2+u+1=3*p^3*t^2) : p%8=1 := by
  have hh := congrArg (· % 8) eq
  rw [Nat.add_mod,Nat.add_mod (u^2),Nat.pow_mod u,hu,Nat.mul_mod,
    Nat.mul_mod 3,Nat.pow_mod p,Nat.pow_mod t] at hh
  have ht : t%8 < 8 := Nat.mod_lt _ (by decide)
  have hp : p%8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases (p%8) <;> first | rfl | interval_cases (t%8) <;> norm_num at hh

/-- Every prime dividing u−1 sees p as a square. -/
theorem away (h3 : p%3=1) (hr : Nat.Prime r) (hd : r ∣ v)
    (eq : (4*v+1)^2+(4*v+1)+1=3*p^3*t^2) : IsSquare (p : ZMod r) := by
  by_cases h : r=3
  · subst r
    rw [← ZMod.natCast_mod p 3,h3,Nat.cast_one]
    exact ⟨1,by simp⟩
  have : Fact r.Prime := ⟨hr⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hne : (3 : ZMod r) ≠ 0 := by exact_mod_cast ZMod.prime_ne_zero r 3 h
  have cast := congrArg (fun x : ℕ => (x : ZMod r)) eq
  push_cast at cast
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd] at cast
  have hstep : (1 : ZMod r) = (p : ZMod r)^3*t^2 := by
    apply mul_left_cancel₀ hne
    linear_combination cast
  refine ⟨(p:ZMod r)^2*t,?_⟩
  linear_combination (p:ZMod r)*hstep

theorem all_square (hp : Nat.Prime p) (h12 : p%12=1)
    (eq : (4*v+1)^2+(4*v+1)+1=3*p^3*t^2)
    (r : ℕ) (hr : r ∈ v.primeFactors) : IsSquare (r : ZMod p) := by
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have : Fact r.Prime := ⟨hpr⟩
  have : Fact p.Prime := ⟨hp⟩
  by_cases h : r=2
  · subst r
    rw [Nat.cast_ofNat]
    exact (ZMod.exists_sq_eq_two_iff (by omega : p≠2)).mpr
      (.inl (eight (by omega : (4*v+1)%8=1) eq))
  apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega : p%4=1) h).mpr
  exact away (by omega) hpr hd eq

theorem pred_square (hp : Nat.Prime p) (h12 : p%12=1) (hv : v≠0)
    (eq : (4*v+1)^2+(4*v+1)+1=3*p^3*t^2) : IsSquare (v : ZMod p) := by
  have all (s : Finset ℕ) (hs : s ⊆ v.primeFactors) :
      IsSquare (∏ r ∈ s, (r:ZMod p)^v.factorization r) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp⟩
    | @insert r s h ih =>
      rw [Finset.prod_insert h]
      exact ((all_square hp h12 eq r (hs (by simp))).pow _).mul
        (ih (fun _ h' => hs (Finset.mem_insert_of_mem h')))
  have cast := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.prod_primeFactors_pow_factorization hv)
  push_cast at cast
  rw [cast]
  exact all _ (fun _ h => h)

end Kernel366
#print axioms Kernel366.eight
#print axioms Kernel366.away
#print axioms Kernel366.all_square
#print axioms Kernel366.pred_square
