import R68Ceiling

namespace Erdos366.Sep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles

open Erdos366.Jets Erdos366.Action Erdos366.Cyclic Erdos366.Rho
variable {E : Type} [Field E] [NumberField E] {l m : ℕ} {b : Set ℝ}
variable (Z : ScaledModel v κ)

variable {α : Type*} {X : ℝ}

/-- The largest common ceiling at a signed shift is itself attained.
It is the smaller of the frame bound and the rescaled energy bound. -/
theorem shift_ceiling (q : Nat.Primes) (L m : ℕ) (s : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ u : Tilt q, u ≠ 0 ∧ 0 < nu q u ∧ nu q u ≤ ceiling q L m ∧
      (q.val:ℝ)^s * nu q u ≤ (n:ℝ) * Real.log q.val ∧
      ∀ x : ℝ, x ≤ ceiling q L m → (q.val:ℝ)^s * x ≤ (n:ℝ) * Real.log q.val → x ≤ nu q u := by
  obtain ⟨P,hP,hP0,_,_,ho⟩ := prime_lift (prism q) s
  have hb := bracket_reduction q P hP
  have hz : reduction q P ≠ 0 := fun h =>
    hP0 (hb.symm.trans ((congrArg (L62.bracket q) h).trans (bracket_zero q)))
  let z := (reduction q P)^n
  have he : (q.val:ℝ)^s * nu q z = n * Real.log q.val := by
    unfold z
    rw [grid_power,nu_eq,val0_bracket,hb]
    calc
      _ = n * (((q.val:ℝ)^s * ord q ((prism q).θ P)) * Real.log q.val) := by ring
      _ = _ := by rw [ho,one_mul]
  have hp : 0 < (q.val:ℝ)^s := zpow_pos (one_pos.trans (prime_gt _)) s
  rcases le_total (nu q z) (ceiling q L m) with h | h
  · have hpos' : 0 < nu q z := pos_of_mul_pos_right
      (he.symm ▸ mul_pos (show 0 < (n:ℝ) by exact_mod_cast hn) (Real.log_pos (prime_gt q))) hp.le
    exact ⟨z,pow_ne_zero _ hz,hpos',h,he.le,fun _ _ hy =>
      le_of_mul_le_mul_left (hy.trans_eq he.symm) hp⟩
  · obtain ⟨t,ht,hx,htop⟩ := top_value (L := L) (m := m) q (show 1 ≤ q.val^(m-L) from pow_pos q.prop.pos (m-L))
    have htc : nu q t = ceiling q L m := by
      rw [htop,top,ceiling,Nat.cast_pow,min_self]
    exact ⟨t,ht,hx,htc.le,(mul_le_mul_of_nonneg_left (htc.le.trans h) hp.le).trans_eq he,
      fun _ hy _ => hy.trans_eq htc.symm⟩

end
end Erdos366.Sep
