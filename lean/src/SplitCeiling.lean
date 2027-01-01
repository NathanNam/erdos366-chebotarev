import SplitGlobal
import PairedPower
import OcticLocal

namespace Split366
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Shape
open OcticGlobal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1300
open Real

theorem numeric :
    log 8/6 + 0.0001 + log 3/2 + max 0 (log 12 + budget 3.87) + log 2 + log 3 < 4.59009 := by
  unfold budget
  beal_num

/-- Unconditional ceiling for the twisted factorization class. -/
theorem ceiling {n u l : ℕ} (hf : Nat.Full 2 n)
    (he : n+1 = u^3) (hl : u=1+3*l^2) : n+1 < 2^396 := by
  by_contra! high
  have hu : 1 < u := by
    by_contra! he'
    have t := Nat.pow_le_pow_left he' 3
    rw [one_pow] at t
    omega
  have hg : Nat.Full 3 (n+1) := he.symm ▸ Paired366.power_full u 3
  let B := -(n:ℤ)
  have eb : B.natAbs = n := by simp [B]
  have ea : (B-1).natAbs = n+1 := by unfold B; omega
  have big : 2^182 ≤ B.natAbs := by rw [eb]; omega
  have hb : (B:Qbar) = 1-(u:Qbar)^3 := by
    have ht : (n:Qbar)+1 = (u:Qbar)^3 := by exact_mod_cast he
    unfold B
    push_cast
    linear_combination -ht
  obtain ⟨X,hx⟩ := IsAlgClosed.exists_pow_nat_eq (B:Qbar) (by decide : 0 < 2)
  obtain ⟨w,h⟩ := factored_exists X
  obtain ⟨v,h'⟩ := factored_exists (-X)
  have loc := OcticScore.allScores h h' hx (by omega) (by omega)
      (eb.symm ▸ hf) (ea.symm ▸ hg)
  have a := reduced Consecutive366.comparison h h' hx hu hl hb big
    (by norm_num : (1:ℝ)<3.87) (OcticScore.price (B-1).natAbs) loc
  rw [ea,eb] at a
  have up := log_le_log (by exact_mod_cast (by omega : 0<n) : (0:ℝ)< n)
    (by exact_mod_cast Nat.le_succ n : (n:ℝ) ≤ ↑(n+1:ℕ))
  have lo := log_le_log (by positivity : (0:ℝ)<2^396)
    (by exact_mod_cast high : (2:ℝ)^396 ≤ ↑(n+1:ℕ))
  rw [log_pow,Nat.cast_ofNat] at lo
  linarith only [a,up,lo,Split366.numeric,log_two_gt_d9]

theorem base {n u l : ℕ} (hf : Nat.Full 2 n)
    (he : n+1 = u^3) (hl : u=1+3*l^2) : u < 2^132 := by
  have ht := ceiling hf he hl
  rw [he] at ht
  exact Paired366.root_bound (M:=395) (by decide) ht

end
end Split366
#print axioms Split366.numeric
#print axioms Split366.ceiling
#print axioms Split366.base
