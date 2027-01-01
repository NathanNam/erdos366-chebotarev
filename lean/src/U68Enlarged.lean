import U68Origin
import U68Common

namespace Erdos366.Product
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
open Erdos366.Raise
open scoped Topology
variable {D : Type} [Finite D] [Nonempty D]

variable {T : ℝ} {δ : Type} [Fintype δ] {Y : δ → Type}
variable {q : ∀ r, D → Y r} {R : δ → Family Z I D}
variable [∀ r, Finite (Y r)] [∀ r, Nonempty (Y r)]

/-- Spectral 7467–7480. Work at arbitrary real floor a, top t and
any common origin c at or below the floor. The formula has no dependence
on c. The base tap is charged exactly once and then subtracted. -/
theorem enlarged_cost {a t c : ℝ} (hc : c ≤ a) (hat : a ≤ t)
    (h : ∀ r, Entry Z I D (t-a) (Y r) (q r) (R r))
    (hu : Uniform (fun x r => q r x)) :
    (Read.tap (up (a-c)) (fun _ => id) ⊔
      (Finset.univ.sup fun r => R r (a-c) (t-a))).cost -
    (Read.tap (up (a-c)) (fun _ => id) : Read Z.series (fun _ => Env.atom I D)).cost =
      Asymptotic.const Z.U (I.mass * (t-a) * ∑ r, Real.log (Nat.card (Y r))) := by
  rw [← lift_floor h (sub_nonneg.mpr hc),Read.cost_raise _ (sub_nonneg.mpr hc),
    add_sub_cancel_right,common_cost (sub_nonneg.mpr hat) h hu]

theorem product_case {a t c : ℝ} (hc : c ≤ a) (hat : a ≤ t)
    {P : δ → Family Z I ((r : δ) → Y r)}
    (h : ∀ r, Entry Z I ((r : δ) → Y r) (t-a) (Y r) (fun x => x r) (P r)) :
    (Read.tap (up (a-c)) (fun _ => id) ⊔
      (Finset.univ.sup fun r => P r (a-c) (t-a))).cost -
    (Read.tap (up (a-c)) (fun _ => id) :
      Read Z.series (fun _ => Env.atom I ((r : δ) → Y r))).cost =
      Asymptotic.const Z.U (I.mass * (t-a) * ∑ r, Real.log (Nat.card (Y r))) :=
  enlarged_cost hc hat h (uniform_id _)

end
end Erdos366.Product
