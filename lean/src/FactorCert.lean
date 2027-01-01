import FactorOrbit

namespace Factor366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput CubeTail366 Three366 QuarticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 12000

variable {p : Nat.Primes} {w Y : PadicAlgCl p.val} {d t q g : ℝ} {b : ℕ}

set_option maxRecDepth 8000

def reject (b p : ℕ) : Bool :=
  let u := 3*b/2
  let n := u^3-1
  decide (u ≤ 1 ∨ 3*b ≠ 2*u+1 ∨ (Nat.Prime p ∧ p ∣ n ∧ ¬ p^2 ∣ n))

def test (a b : ℕ) : List ℕ → Bool
  | [] => decide (2*2^152+1 < 3*b)
  | p :: ps => reject b p && test (2*a+3*b) (a+2*b) ps

theorem sound {n u a b m : ℕ} {ps : List ℕ}
    (hn : 0<n) (hf : Nat.Full 2 n) (hu : n+1=u^3) (hb : u<2^152)
    (h : test a b ps=true) (hit : 3*(walk a b m).2 = 2*u+1) : False := by
  induction ps generalizing a b m with
  | nil =>
    simp only [test,decide_eq_true_eq] at h
    have lo := walk_lb a b m
    omega
  | cons p ps ih =>
    rw [test,Bool.and_eq_true] at h
    cases m with
    | succ m => exact ih h.2 hit
    | zero =>
      change 3*b=2*u+1 at hit
      have hu' : 1<u := by
        by_contra! ht
        have := Nat.pow_le_pow_left ht 3
        rw [one_pow] at this
        omega
      have e := h.1
      simp only [reject,decide_eq_true_eq] at e
      rw [show 3*b/2=u by omega,← hu,Nat.add_sub_cancel] at e
      rcases e with q|q|⟨hp,d,nd⟩
      · omega
      · exact q hit
      exact nd (hf p (Nat.mem_primeFactors.mpr ⟨hp,d,hn.ne'⟩))

/-- Entry m excludes the m-th Pell solution. The value 2 is a filler for
    the parity and endpoint cases, which require no prime witness. -/
def certificate : List ℕ :=
  [2,2,2,7,2,13,2,5,2,7,2,7,2,5,2,31,2,7,2,5,2,11,2,23,2,5,2,337,2,13,
   2,11,2,7,2,7,2,5,2,79,2,7,2,5,2,23,2,31,2,5,2,7,2,13,2,5,2,41,2,7,
   2,11,2,127,2,7,2,5,2,67,2,11,2,5,2,7,2,157,2,5,2]

theorem verified : test 1 0 certificate=true := by decide +kernel

theorem no_square_class {n u : ℕ} (hn : 0<n) (hf : Nat.Full 2 n)
    (hu : n+1=u^3) (k : ℕ) : u^2+u+1 ≠ 3*k^2 := by
  intro h
  have hg : Nat.Full 3 (n+1) := hu.symm ▸ Paired366.power_full u 3
  have ub : n+1 < 2^456 := lt_of_le_of_lt (le_max_left _ _)
    (Consecutive366.uniform (Nat.succ_pos n) hn (.inl rfl) hg hf)
  have hb : u<2^152 := by
    rw [hu] at ub
    by_contra! large
    exact ub.not_ge ((by decide : (2:ℕ)^456 ≤ (2^152)^3).trans (Nat.pow_le_pow_left large 3))
  obtain ⟨m,hit⟩ := pell_data h
  exact sound hn hf hu hb verified hit

end
end Factor366
#print axioms Factor366.sound
#print axioms Factor366.verified
#print axioms Factor366.no_square_class
