import U68Low
import U68Fiber
import U68Bound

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

/-- The product coordinates are observed together, including when there
are no coordinates. The label itself can contain additional information. -/
theorem initial_read (h : ∀ r, Entry Z I D T (Y r) (q r) (R r)) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t →
      (Finset.univ.sup fun r => R r 0 t) = Read.tap (up t) (fun _ x r => q r x) := by
  have hh : ∀ᶠ t : ℝ in 𝓝 0, ∀ r, 0 ≤ t → R r 0 t = Read.tap (up t) (fun _ => q r) :=
    eventually_all.mpr fun r => starts (h r)
  filter_upwards [hh] with t hr ht
  refine Read.ext fun W x hx => ?_
  rw [World.sees_finset_sup,World.sees_tap,and_iff_right hx,and_iff_right hx,
    World.at_pi (X := fun r _ => Y r)]
  simp only [fun r => hr r ht,World.sees_tap,hx,Finset.mem_univ,forall_true_left,true_and]

variable [∀ r, Finite (Y r)] [∀ r, Nonempty (Y r)]

/-- The same neighborhood works for every coordinate by finiteness. -/
theorem initial (h : ∀ r, Entry Z I D T (Y r) (q r) (R r))
    (hu : Uniform (fun x r => q r x)) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t →
      (Finset.univ.sup fun r => R r 0 t).cost =
        Asymptotic.const Z.U (I.mass * t * ∑ r, Real.log (Nat.card (Y r))) := by
  filter_upwards [initial_read h] with t hr ht
  rw [hr ht,fiber_cost Z I hu ht,log_card_product Y]

end
end Erdos366.Product
