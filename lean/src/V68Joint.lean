import V68Local
import V68Prepare
import V68Shift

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

variable {δ : Type} [Fintype δ] {Y : δ → Type} [∀ r, Finite (Y r)] [∀ r, Nonempty (Y r)]
    {q : ∀ r, D → Y r} {Q : δ → ℝ → Read Z.series (fun _ => Env.atom I D)}
    {s : δ → ℝ}

/-- Joint formula of Spectral 6.8(vi), lines 6861–6883. The only input
requests are the original ones. No enlarged order, band, precision,
height, cost estimate or compatible lift is required. -/
theorem tile_cost {a c : ℝ} (hc : c ≤ a)
    (h : ∀ r, Original Z I D (Y r) (q r) (Q r) (s r))
    (hu : Uniform (fun x r => q r x)) :
    (Read.tap (up (a-c)) (fun _ => id) ⊔ (Finset.univ.sup fun r => Q r (a-c))).cost -
      (Read.tap (up (a-c)) (fun _ => id) : Read Z.series (fun _ => Env.atom I D)).cost =
      Asymptotic.const Z.U (I.mass * ∑ r, s r) := by
  have hF : ∀ᶠ T : ℝ in atTop, ∀ r,
      ∃ R, Request Z I D T (Y r) (q r) R (s r) ∧ Q r 0 = R 0 :=
    eventually_all.mpr fun r => prepare (h r)
  obtain ⟨T,ht,hh⟩ := ((eventually_ge_atTop 0).and hF).exists
  choose R hR heq using hh
  rw [← original_floor h (sub_nonneg.mpr hc),Read.cost_raise _ (sub_nonneg.mpr hc),
    add_sub_cancel_right]
  simp only [heq]
  exact grouped_zero ht hR hu

/-- The product of fresh variables with no spare fiber. -/
theorem independent_tiles {a c : ℝ} (hc : c ≤ a)
    {P : δ → ℝ → Read Z.series (fun _ => Env.atom I ((r : δ) → Y r))}
    (h : ∀ r, Original Z I ((r : δ) → Y r) (Y r) (fun x => x r) (P r) (s r)) :
    (Read.tap (up (a-c)) (fun _ => id) ⊔ (Finset.univ.sup fun r => P r (a-c))).cost -
      (Read.tap (up (a-c)) (fun _ => id) :
        Read Z.series (fun _ => Env.atom I ((r : δ) → Y r))).cost =
      Asymptotic.const Z.U (I.mass * ∑ r, s r) :=
  tile_cost hc h (uniform_id _)

end
end Erdos366.Product
