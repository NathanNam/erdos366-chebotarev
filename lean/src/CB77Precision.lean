import CB77Basic
namespace Erdos366.MarkerGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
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
open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
open Erdos366.Frob Erdos366.Tile Erdos366.Raise

open Erdos366.First Erdos366.Product Erdos366.Scale
open scoped NumberField


open Erdos366.DriftGate Erdos366.Gate
open Erdos366.QuotientTerm Erdos366.RingGate Erdos366.Fork107
variable {Z : ScaledModel v κ} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  {ι : E →+* ℂ_[v.resPrime]} {σ : E ≃ₐ[ℚ] E} {n L m J d : ℕ}
open Erdos366.CoordinateGate

variable {β : Type}

/-- One cutoff handles all finitely many leaf energies and the root.
At every precision L a suitable frame exists. Every frame above the
power threshold gives the same budget. -/
theorem precision [Finite β] (q : Nat.Primes) (r : ℝ) (e : β → ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ L : ℕ,
      (∃ m : ℕ, L < m ∧ n ≤ q.val^(m-L)) ∧
      ∀ m : ℕ, n ≤ q.val^(m-L) →
        r ≤ top q n L m ∧ ∀ l, e l ≤ top q n L m := by
  obtain ⟨b,hb⟩ := (Set.finite_range e).bddAbove
  have hl := Real.log_pos (prime_gt q)
  obtain ⟨N,hN⟩ := exists_nat_gt (max r b / Real.log q.val)
  refine ⟨N+1,Nat.succ_pos _,fun n hn L => ⟨?_,?_⟩⟩
  · obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt n q.prop.one_lt
    refine ⟨L+(k+1),by omega,?_⟩
    rw [Nat.add_sub_cancel_left]
    exact hk.le.trans (Nat.pow_le_pow_right q.prop.pos (Nat.le_succ k))
  intro m hm
  have hpow : (n:ℝ) ≤ (q.val:ℝ)^(m-L) := by exact_mod_cast hm
  have hnn : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have h := (div_le_iff₀ hl).mp (hN.le.trans hnn)
  rw [top,min_eq_left hpow]
  exact ⟨(le_max_left r b).trans h,fun l =>
    (hb (Set.mem_range_self l)).trans ((le_max_right r b).trans h)⟩

/-- Change every leaf of an ordered computation without requiring
injective node labels or a nonempty selection. -/
theorem pass_leaves {P Q : Sector → β → Prop} {t : Tree β Unit}
    (f : ∀ B l, P B l → Q B l) (h : Leaves P t) : Leaves Q t := by
  induction t with
  | leaf B l => exact f B l h
  | node B u l r il ir => exact ⟨il h.1,ir h.2⟩

end
end Erdos366.MarkerGate
