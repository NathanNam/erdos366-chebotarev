import DA12Targets

namespace Erdos366.Phases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Real

/-- Transparent transfer from the grid to the genuine periods. -/
theorem true_period {k : ℕ} {L G : ℝ} {m : Circles k → ℕ} {R : Circles k → ℝ}
    (hl : 0 ≤ L)
    (band : ∀ i, target k G L i ≤ mesh L*m i ∧ mesh L*m i ≤ target k G L i+1)
    (near : ∀ i, |R i - mesh L*m i| ≤ halo L) (i : Circles k) :
    target k G L i-1 ≤ R i ∧ R i ≤ target k G L i+2 := by
  have h : halo L ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (pow_nonneg hl 3))
  obtain ⟨a,b⟩ := band i
  obtain ⟨c,d⟩ := abs_le.mp (near i)
  constructor <;> linarith only [a,b,c,d,h]

/-- The nominal length increase between consecutive symbol periods
is controlled additively before subtracting the prescribed pattern. -/
theorem successive {k : ℕ} {L G : ℝ} {m : Circles k → ℕ} {R : Circles k → ℝ}
    (hl : 0 ≤ L)
    (band : ∀ i, target k G L i ≤ mesh L*m i ∧ mesh L*m i ≤ target k G L i+1)
    (near : ∀ i, |R i - mesh L*m i| ≤ halo L) (s : Fin k) :
    |R (some s.succ) - R (some s.castSucc) - L^8| ≤ 3 := by
  obtain ⟨a,b⟩ := true_period hl band near (some s.succ)
  obtain ⟨c,d⟩ := true_period hl band near (some s.castSucc)
  simp only [target,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] at a b c d
  exact abs_le.mpr ⟨by linarith only [a,d],by linarith only [b,c]⟩

/-- No asymptotic hypothesis on the translation is needed to absorb
every pre-translation offset bounded by a fixed multiple of L⁸. -/
theorem box_fits {G L D : ℝ} (g : exp L = G) (hl : 0 ≤ L)
    (hd : 2*D*9^9 ≤ L) : D*L^8 ≤ G/2 := by
  have a : L/9 ≤ exp (L/9) := by linarith only [add_one_le_exp (L/9)]
  have b := pow_le_pow_left₀ (by linarith only [hl]) a 9
  rw [← exp_nat_mul,show ((9:ℕ):ℝ)*(L/9) = L by push_cast; ring,g] at b
  nlinarith only [b,mul_le_mul_of_nonneg_right hd (show 0 ≤ L^8 by positivity)]

end
end Erdos366.Phases
