import Y69Source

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
variable {E : Type} [Field E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

def lower (E : Type) [Field E] (q : Nat.Primes) (h : n ≤ N) :
    ModO E (q.val^N) →+* ModO E (q.val^n) :=
  ModO.lift (modO (q.val^n)) (by
    obtain ⟨a,ha⟩ := pow_dvd_pow q.val h
    rw [ha,Nat.cast_mul,ModO.cast_self,zero_mul])

theorem lower_mod (q : Nat.Primes) (h : n ≤ N) (x : 𝓞 E) :
    lower E q h (modO (q.val^N) x) = modO (q.val^n) x :=
  ModO.lift_modO ..

theorem lower_surj (E : Type) [Field E] (q : Nat.Primes) (h : n ≤ N) :
    Function.Surjective (lower E q h) := by
  intro y
  obtain ⟨x,rfl⟩ := modO_surjective y
  exact ⟨_,lower_mod q h x⟩

theorem lower_trans (q : Nat.Primes) (h : n ≤ N) (k : N ≤ L)
    (x : ModO E (q.val^L)) :
    lower E q h (lower E q k x) = lower E q (h.trans k) x := by
  obtain ⟨x,rfl⟩ := modO_surjective x
  rw [lower_mod,lower_mod,lower_mod]

theorem lower_self (q : Nat.Primes) (n : ℕ) (x : ModO E (q.val^n)) :
    lower E q (le_refl n) x = x := by
  obtain ⟨x,rfl⟩ := modO_surjective x
  rw [lower_mod]

end
end Erdos366.Rho
