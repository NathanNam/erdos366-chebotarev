import C64Digit
import C64Kernel

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val

theorem prime_loss (I : Sector) (k : ℕ) (h : Fits Z (k+1) f) :
    (kernel (master Z I h) (fun _ => p)).cap = ∫ r, f r ∂logHaar := by
  rw [cap_kernel]
  apply first_loss _ (pull_nat _ p) k _ _ (last Z I k h)
  · intro j
    simpa only [Nat.cast_pow] using t_cast Z (k+1) j
  · rw [capacity,Nat.cast_succ]

theorem prime_survives (I : Sector) (k : ℕ) (h : Fits Z (k+1) f) :
    ((master Z I h).pull (mult (fun _ => p))).cap = k * ∫ r, f r ∂logHaar := by
  have e := prime_loss Z I k h
  rw [cap_kernel,capacity,Nat.cast_succ,add_mul,one_mul] at e
  linarith

end
end Erdos366.Columns
