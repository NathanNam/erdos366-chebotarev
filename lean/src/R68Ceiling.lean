import R68Observation

namespace Erdos366.Rho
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
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}

def top (q : Nat.Primes) (n L m : ℕ) : ℝ :=
  min (n:ℝ) ((q.val:ℝ)^(m-L)) * Real.log q.val

theorem top_min (q : Nat.Primes) (n L m : ℕ) :
    top q n L m = min ((n:ℝ) * Real.log q.val) (ceiling q L m) := by
  rw [top,ceiling,min_mul_of_nonneg _ _ (Real.log_pos (prime_gt q)).le]

theorem top_value (q : Nat.Primes) {n L m : ℕ} (hn : 1 ≤ n) :
    ∃ z : Tilt q, z ≠ 0 ∧ 0 < nu q z ∧ nu q z = top q n L m := by
  obtain ⟨P,hP,hP0,_,_,ho⟩ := prime_lift (prism q) 0
  rw [zpow_zero,one_mul] at ho
  have he := bracket_reduction q P hP
  have hz : reduction q P ≠ 0 := fun h =>
    hP0 (he.symm.trans ((congrArg (L62.bracket q) h).trans (bracket_zero q)))
  have hx : nu q (reduction q P) = Real.log q.val := by
    rw [nu_eq,val0_bracket,he,ho,one_mul]
  let k := min n (q.val^(m-L))
  have hk : 0 < k := lt_min hn (pow_pos q.prop.pos _)
  refine ⟨_,pow_ne_zero k hz,?_,?_⟩
  · rw [grid_power,hx]
    exact mul_pos (by exact_mod_cast hk) (Real.log_pos (prime_gt q))
  · rw [grid_power,hx,top]
    simp only [k,Nat.cast_min,Nat.cast_pow]

theorem lower_top (q : Nat.Primes) {n l m L M : ℕ} (hn : 1 ≤ n) :
    ∃ z : Tilt q, z ≠ 0 ∧ 0 < nu q z ∧ nu q z = min (top q n l m) (top q n L M) := by
  rcases le_total (top q n l m) (top q n L M) with h|h
  · rw [min_eq_left h]; exact top_value q hn
  · rw [min_eq_right h]; exact top_value q hn

end
end Erdos366.Rho
