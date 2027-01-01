import S14High
import R68Source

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

open Erdos366.Rho
variable {α' β' : Type*}

variable {q : ℝ} {F : β' → ℝ → ℝ} {D : Finset β'}

theorem expand_exp (q : ℝ) (hq : 1 < q) (i : ℤ) (hm : L < m)
    (hk : L < k) (he : (k:ℤ) = (m:ℤ)+i) :
    q^(k-L) = q^i * q^(m-L) := by
  have hp := (zero_lt_one.trans hq).ne'
  rw [← zpow_natCast,← zpow_natCast,← zpow_add₀ hp]
  congr 1
  omega

theorem top_nonneg (q : Nat.Primes) (n L m : ℕ) : 0 ≤ top q n L m := by
  unfold top
  have := Real.log_pos (prime_gt q)
  positivity

theorem more_energy (q : Nat.Primes) (h : (n:ℝ) ≤ (q.val:ℝ)^(k-L))
    (hf : Admissible b (top q n L M) f) : Admissible b (top q n L k) f := by
  refine ⟨hf.1,hf.2.1,?_⟩
  filter_upwards [hf.2.2] with z hz
  intro h'
  refine (hz h').trans ?_
  rw [top,top,min_eq_left h]
  exact mul_le_mul_of_nonneg_right (min_le_left ..) (Real.log_pos (prime_gt q)).le

theorem zoom_bounds (q : Nat.Primes) (i : ℤ) (hm : L < m) (hk : L < k)
    (he : (k:ℤ) = (m:ℤ)+i) (hc : (n:ℝ) ≤ (q.val:ℝ)^(k-L))
    (hf : Admissible b (top q n L M) f) :
    ∀ᵐ z ∂logHaar, z ∈ Ico (1:ℝ) q.val →
      z * slice q.val i f z ≤ ceiling q L m ∧
      (q.val:ℝ)^i * (z * slice q.val i f z) ≤ (n:ℝ) * Real.log q.val := by
  have hw := more_energy q hc hf
  have h1 : ∀ᵐ x ∂logHaar, x*f x ≤ top q n L k := by
    filter_upwards [hw.2.1,hw.2.2] with x hx hy
    by_cases h : x ∈ b
    · exact hy h
    rw [hx h,mul_zero]
    exact top_nonneg ..
  have hp := zpow_pos (zero_lt_one.trans (prime_gt q)) i
  filter_upwards [scaled_ae hp h1] with z hz
  intro h
  rw [slice,indicator_of_mem h]
  rw [top_min] at hz
  obtain ⟨ha,hb⟩ := le_min_iff.mp hz
  rw [ceiling,expand_exp _ (prime_gt q) i hm hk he,mul_assoc] at hb
  rw [mul_assoc] at ha hb
  exact ⟨le_of_mul_le_mul_left hb hp,ha⟩

end
end Erdos366.Sep
