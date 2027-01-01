import S14Source

namespace Erdos366.Frob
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
open Erdos366.Jets Erdos366.Action Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n L l m j r : ℕ} {b : Set ℝ}
variable {X x : ℝ} {u : Tilt v.resPrime}

/-- An attained energy strictly inside any prescribed positive interval. -/
theorem inside_energy (q : Nat.Primes) {y X : ℝ} (hy : 0 ≤ y) (h : y < X) :
    ∃ z : Tilt q, z ≠ 0 ∧ y < nu q z ∧ nu q z < X := by
  obtain ⟨w,hw,hpos,_⟩ := top_value (L := 1) (m := 2) q (show 1 ≤ 1 by decide)
  obtain ⟨t,ht,htx,k,hk⟩ := grid_root hw (half_pos (sub_pos.mpr h))
  have hp : 0 < nu q t :=
    pos_of_mul_pos_right (hk.symm ▸ hpos) (Nat.cast_nonneg k)
  let d := ⌊y / nu q t⌋₊
  have hd : y / nu q t < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have hlo : (d:ℝ) ≤ y / nu q t := Nat.floor_le (div_nonneg hy hp.le)
  refine ⟨t^(d+1),pow_ne_zero _ ht,?_,?_⟩
  · rw [grid_power,Nat.cast_succ]
    exact (div_lt_iff₀ hp).mp hd
  · rw [grid_power,Nat.cast_succ,add_mul,one_mul]
    linarith [(le_div_iff₀ hp).mp hlo]

/-- Even the upper endpoint fits every sufficiently large energy
bound, and then every sufficiently deep root index at each valid length. -/
theorem cofinal_energy (q : Nat.Primes) (A : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : ℕ, ∃ M : ℕ, L < M ∧
      ∀ m ≥ M, A ≤ top q n L m := by
  have hq := prime_gt q
  have hl := Real.log_pos hq
  obtain ⟨N,hN⟩ := exists_nat_gt (A / Real.log q.val)
  refine ⟨N+1,Nat.succ_pos _,?_⟩
  intro n hn L
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (n:ℝ) hq
  refine ⟨L+d+1,by omega,?_⟩
  intro m hm
  have ht : (n:ℝ) ≤ (q.val:ℝ)^(m-L) := hd.le.trans
    (pow_le_pow_right₀ hq.le (by omega))
  rw [top,min_eq_left ht]
  exact ((div_lt_iff₀ hl).mp hN).le.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_lt hn)) hl.le)

end
end Erdos366.Frob
