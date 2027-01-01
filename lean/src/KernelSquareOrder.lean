import OddLimit
namespace Kernel366
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 50000

set_option maxRecDepth 4000

/-- A residue obtained after j modular squarings. -/
def squarings (a M : ℕ) : ℕ → ℕ
  | 0 => a
  | j+1 => (squarings a M j)^2 % M

theorem squarings_cast {p M : ℕ} (hd : p ∣ M) (a j : ℕ) :
    (squarings a M j : ZMod p) = (a : ZMod p)^(2^j) := by
  induction j with
  | zero => simp [squarings]
  | succ j ih =>
    rw [squarings, (ZMod.natCast_eq_natCast_iff _ _ p).mpr
      ((Nat.mod_modEq _ M).of_dvd hd), Nat.cast_pow, ih, pow_succ 2 j, pow_mul]

/-- Obtaining minus one after j squarings forces
every divisor greater than two to be at least 2^(j+1). -/
theorem order_bound {M a j p : ℕ} (hs : squarings a M j + 1 = M)
    (hp : 2<p) (hd : p ∣ M) : 2^(j+1) ≤ p := by
  let : NeZero p := ⟨by omega⟩
  have he : (a : ZMod p)^(2^j) + 1 = 0 := by
    rw [← squarings_cast hd, ← Nat.cast_add_one, hs, ZMod.natCast_eq_zero_iff]
    exact hd
  have hne : (a : ZMod p)^(2^j) ≠ 1 := by
    intro eq
    rw [eq, one_add_one_eq_two] at he
    have ht : (↑(2 : ℕ) : ZMod p) = 0 := by simpa using he
    have := (ZMod.natCast_eq_zero_iff _ _).mp ht
    exact hp.not_ge (Nat.le_of_dvd (by decide) this)
  have hfin : (a : ZMod p)^(2^(j+1)) = 1 := by
    rw [pow_succ 2 j, pow_mul, eq_neg_of_add_eq_zero_left he, neg_sq, one_pow]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := orderOf_le_card (x := (a : ZMod p))
  rwa [orderOf_eq_prime_pow hne hfin, Nat.card_eq_fintype_card, ZMod.card] at h

end Kernel366
#print axioms Kernel366.squarings_cast
#print axioms Kernel366.order_bound
