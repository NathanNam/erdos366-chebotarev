import SieveGain
import SieveCut
import SieveSize

namespace Sieve366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal OcticInput Mixed366 Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 12000

open Weighted93

theorem bill (a n : ℕ) : HasPrimeSum (enhanced a n)
    (0.10006125 * log a - log 2 - log 3 +
    unitCost * (log (mass a) - 20 * log a) +
    unitCost * atTwo a * log 2 + unitCost * atThree a n * log 3 +
    unitCost * 35 * log 5) := by
  have h := (Mixed366.price a n).add
    (HasPrimeSum.single (show Nat.Prime 5 by decide) (unitCost * 35))
  unfold enhanced
  simpa only [Nat.cast_ofNat] using h

theorem pay : Pay := by
  intro n hn hf hg h5
  let B := -(n:ℤ)
  have eb : B.natAbs = n := by simp [B]
  have big : 2^182 ≤ B.natAbs := eb.symm ▸ hn
  have hpos : 0<n := by omega
  have up := log_le_log (by exact_mod_cast hpos : (0:ℝ)< n)
    (by exact_mod_cast Nat.le_succ n : (n:ℝ) ≤ ↑(n+1:ℕ))
  obtain ⟨X,hx⟩ := IsAlgClosed.exists_pow_nat_eq (B:Qbar) (by decide : 0 < 2)
  obtain ⟨w,h⟩ := factored_exists X
  obtain ⟨v,h'⟩ := factored_exists (-X)
  have loc := scores hpos hf hg h5 h h' hx
  have z := OcticGlobal.full_bound comparison h h' hx big
    (by norm_num : (1:ℝ)<3.87) (bill (n+1) n) loc
  rw [eb] at z
  unfold unitCost at z ⊢
  linarith only [z,up,OcticScore.sharper_cost]

theorem fifth {n : ℕ} (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1))
    (h5 : (n+1).factorization 5=5) :
    mass (n+1) * tax (n+1) n * 5^35 < 5*2^9111 ∧
    weight (n+1) < 2^903 ∧ n+1 < 2^445 ∧
    1000000 * (n+1) < 1127051 * 2^444 := by
  have h := Sieve366.ceiling pay hf hg h5
  exact ⟨h,Sieve366.weight_bound pay hf hg h5,size h5 h,size_sharp h5 h⟩

end
end Sieve366
#print axioms Sieve366.bill
#print axioms Sieve366.pay
#print axioms Sieve366.fifth
