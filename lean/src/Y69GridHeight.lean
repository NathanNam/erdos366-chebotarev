import Y69Grid

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set Erdos366.Columns OAI.NumberTheory.Beal.Profile
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets

variable {q : Nat.Primes}

theorem grid_power (q : Nat.Primes) (z : Tilt q) (k : ℕ) :
    nu q (z^k) = (k:ℝ) * nu q z := by
  have h : ((z^k).untilt : ℂ_[q]) = (z.untilt : ℂ_[q])^k :=
    congrArg Subtype.val (map_pow PreTilt.untilt z k)
  rw [nu,nu,h,norm_pow,Real.log_pow,mul_neg]

theorem grid_root {w : Tilt q} (hw : w ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ z : Tilt q, z ≠ 0 ∧ nu q z ≤ ε ∧ ∃ k : ℕ, (k:ℝ)*nu q z = nu q w := by
  have hq : (1:ℝ) < q.val := by exact_mod_cast q.prop.one_lt
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (nu q w / ε) hq
  let e := iterateFrobeniusEquiv (Tilt q) q m
  let z := e.symm w
  have hz : z ≠ 0 := (map_ne_zero_iff e.symm e.symm.injective).mpr hw
  have hr : z^(q.val^m) = w := e.apply_symm_apply w
  have hg := (grid_power q z (q.val^m)).symm.trans (congrArg (nu q) hr)
  refine ⟨z,hz,?_,q.val^m,hg⟩
  rw [Nat.cast_pow] at hg
  have hp := pow_pos (zero_lt_one.trans hq) m
  apply le_of_lt
  apply (mul_lt_mul_iff_right₀ hp).mp
  rw [hg]
  exact (div_lt_iff₀ he).mp hm

theorem grid_tile {X : ℝ} {b : Set ℝ} (hb : IsBand b) {z : Tilt q}
    (hz : z ≠ 0) (k : ℕ) (hk : (k:ℝ)*nu q z ≤ X) :
    Steps q X (level b ((k:ℝ)*nu q z)) := by
  rw [← grid_power] at hk ⊢
  exact Steps.tile hb (z^k) (pow_ne_zero _ hz) ⟨height_nonneg _ _,hk⟩

end
end Erdos366.Cyclic
