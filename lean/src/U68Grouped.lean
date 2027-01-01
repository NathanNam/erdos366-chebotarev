import U68Extend
import U68Enlarged
import U68RequestShift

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
    [∀ r, Finite (Y r)] [∀ r, Nonempty (Y r)]
    {q : ∀ r, D → Y r} {Q : δ → ℝ → Read Z.series (fun _ => Env.atom I D)}
    {s : δ → ℝ}

theorem grouped_zero (ht : 0 ≤ T) (h : ∀ r, Request Z I D T (Y r) (q r) (Q r) (s r))
    (hu : Uniform (fun x r => q r x)) :
    (Finset.univ.sup fun r => Q r 0).cost = Asymptotic.const Z.U (I.mass * ∑ r, s r) := by
  choose R hR hQ hd using fun r => extend_request ht (h r)
  have hcost := common_cost ht hR hu
  rw [Finset.mul_sum,map_sum] at hcost ⊢
  exact recover_cost (fun r => R r 0 T) (fun r => Q r 0)
    (fun r => Asymptotic.const Z.U (I.mass * T * Real.log (Nat.card (Y r))))
    (fun r => Asymptotic.const Z.U (I.mass * s r)) hcost hQ hd

/-- Spectral 6861–6883 once the full bands and admissible enlarged
precision have been supplied. Request.jet encodes the actual layer sums,
and Request.tap encodes the ordinary increments above the common floor. -/
theorem grouped_cost {a c : ℝ} (hc : c ≤ a) (ht : 0 ≤ T)
    (h : ∀ r, Request Z I D T (Y r) (q r) (Q r) (s r))
    (hu : Uniform (fun x r => q r x)) :
    (Read.tap (up (a-c)) (fun _ => id) ⊔ (Finset.univ.sup fun r => Q r (a-c))).cost -
      (Read.tap (up (a-c)) (fun _ => id) : Read Z.series (fun _ => Env.atom I D)).cost =
      Asymptotic.const Z.U (I.mass * ∑ r, s r) := by
  rw [← request_floor h (sub_nonneg.mpr hc),Read.cost_raise _ (sub_nonneg.mpr hc),
    add_sub_cancel_right,grouped_zero ht h hu]

end
end Erdos366.Product
