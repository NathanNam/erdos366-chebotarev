import AF21Portal
import Mathlib.Data.Nat.Factorization.Basic

namespace Erdos366.BlockFlag
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set MeasureTheory Filter
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
open Erdos366.Cells
open Erdos366.Primary Erdos366.Fibres Erdos366.Depth
open scoped TensorProduct
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
variable {m k r : ℕ}

def exponent (p : Nat.Primes) (n : ℕ) := n.factorization p.val

def cofactor (p : Nat.Primes) (n : ℕ) := n / p.val ^ exponent p n

theorem factor (p : Nat.Primes) (n : ℕ) :
    p.val ^ exponent p n * cofactor p n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n p.val

theorem primary_dvd (p : Nat.Primes) (n : ℕ) : p.val ^ exponent p n ∣ n :=
  ⟨cofactor p n,(factor p n).symm⟩

theorem prime_to (p : Nat.Primes) (n L : ℕ) [NeZero n] :
    (cofactor p n).Coprime (p.val ^ L) :=
  (Nat.coprime_ordCompl p.property (NeZero.ne n)).symm.pow_right _

theorem primary_flag_dvd (p : Nat.Primes) (P n : ℕ) {L : ℕ} (hd : p.val^L ∣ n) :
    p.val ^ exponent p P * p.val^L ∣ P*n :=
  Nat.mul_dvd_mul (primary_dvd p P) hd

theorem flag_depth (p : Nat.Primes) (P n : ℕ) [NeZero P] [NeZero n] :
    exponent p (P*n) = exponent p P + exponent p n := by
  simp only [exponent,Nat.factorization_mul (NeZero.ne P) (NeZero.ne n),Finsupp.add_apply]

end
end Erdos366.BlockFlag
