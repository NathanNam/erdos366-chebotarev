import X68Lift

namespace Erdos366.Scale
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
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
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob Erdos366.Tile

open scoped Topology
variable {D : Type} [Finite D] [Nonempty D]

variable {q : Nat.Primes} (G : Fontaine.Branch q E)
local notation "A" => IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers E (Tile.place G)
local notation "F" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E (Tile.place G)

def digit : ℝ := Real.log q.val / (Tile.place G).e

def localHeight (x : A) : ℝ :=
  -(((Valued.v (algebraMap A F x)).log : ℤ) : ℝ) * digit G

theorem digit_pos : 0 < digit G :=
  div_pos (log_prime_pos _) (by exact_mod_cast (Tile.place G).e_pos)

theorem amounts {x : A} {ℓ : ℕ} (hj : 1 ≤ j)
    (hx : Valued.v (algebraMap A F x) = WithZero.exp (-(ℓ:ℤ))) :
    localHeight G x + (j-1:ℝ) * digit G = ((ℓ+j-1:ℕ):ℝ) * digit G ∧
    max 0 (localHeight G x - (j-1:ℝ) * digit G) = ((ℓ+1-j:ℕ):ℝ) * digit G := by
  have h : localHeight G x = ℓ * digit G := by
    rw [localHeight,hx,WithZero.log_exp]
    simp
  rw [h]
  constructor
  · rw [Nat.cast_sub (by omega : 1 ≤ ℓ+j),Nat.cast_add,Nat.cast_one]
    ring
  rcases le_total j (ℓ+1) with h'|h'
  · rw [Nat.cast_sub h',Nat.cast_add,Nat.cast_one,max_eq_right]
    · ring
    · rw [← sub_mul]
      exact mul_nonneg (by have : (j:ℝ) ≤ ℓ+1 := by exact_mod_cast h'
                           linarith) (digit_pos G).le
  · rw [Nat.sub_eq_zero_of_le h',Nat.cast_zero,zero_mul,max_eq_left]
    rw [← sub_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by have : (ℓ:ℝ)+1 ≤ j := by exact_mod_cast h'
                                             linarith) (digit_pos G).le

end
end Erdos366.Scale
