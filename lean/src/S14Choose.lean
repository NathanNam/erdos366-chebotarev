import S14Sum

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

theorem choose_index (q : ℝ) (hq : 1 < q) (n L : ℕ) (S : Finset ℤ) :
    ∃ m : ℕ, L < m ∧ ∀ i∈S, ∃ k : ℕ, (k:ℤ) = (m:ℤ)+i ∧ L < k ∧ (n:ℝ) ≤ q^(k-L) := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (n:ℝ) hq
  let D := S.sup (fun i => i.natAbs)
  refine ⟨L+N+D+1,by omega,?_⟩
  intro i hi
  have hx : i.natAbs ≤ D := Finset.le_sup (f := fun i => i.natAbs) hi
  let k := (↑(L+N+D+1:ℕ)+i : ℤ).toNat
  refine ⟨k,by unfold k;omega,by unfold k;omega,hN.le.trans ?_⟩
  exact pow_le_pow_right₀ hq.le (by unfold k;omega)

end
end Erdos366.Sep
