import U68Initial
import U68Convex
import U68BoundEntry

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

theorem as_slope (Z : ScaledModel v κ) (I : Sector) (t c : ℝ) :
    Asymptotic.const Z.U (I.mass * t * c) = t • Asymptotic.const Z.U (I.mass * c) := by
  rw [← map_smul,smul_eq_mul]
  congr 1
  ring

/-- Spectral 7467–7480 in floor-zero coordinates. Both endpoint estimates
are proved for the very same list, including the same lifts. -/
theorem common_cost (hT : 0 ≤ T) (h : ∀ r, Entry Z I D T (Y r) (q r) (R r))
    (hu : Uniform (fun x r => q r x)) :
    (Finset.univ.sup fun r => R r 0 T).cost =
      Asymptotic.const Z.U (I.mass * T * ∑ r, Real.log (Nat.card (Y r))) := by
  have he := initial h hu
  rcases hT.eq_or_lt with h0|ht
  · subst T
    exact he.self_of_nhds le_rfl
  let S := Asymptotic.const Z.U (I.mass * ∑ r, Real.log (Nat.card (Y r)))
  have hb : (Finset.univ.sup fun r => R r 0 0).cost = 0 := by
    simpa only [mul_zero,zero_mul,map_zero] using he.self_of_nhds (le_refl _)
  have near : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ s ≤ T := by
    have hi : ∀ᶠ s in 𝓝[>] (0:ℝ), s < T := (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hi] with x hx hy using ⟨hx,hy.le⟩
  obtain ⟨s,⟨hs,hst⟩,hh⟩ := (near.and (he.filter_mono nhdsWithin_le_nhds)).exists
  have low : s • S = (Finset.univ.sup fun r => R r 0 s).cost :=
    (as_slope Z I s _).symm.trans (hh hs.le).symm
  have high : (Finset.univ.sup fun r => R r 0 T).cost ≤ T • S :=
    (family_cost Z I hT h).trans_eq (as_slope Z I T _)
  have sat := joint_saturation (d := Finset.univ) (F₀ := fun r => R r 0 0)
    (F₁ := fun r => R r 0 T) (Fm := fun r => R r 0 s) ⊥ S hs hst
    (fun r _ => convex (h r) hs hst) (by simpa only [bot_sup_eq,hb,sub_zero] using low.le)
    (by simpa only [bot_sup_eq,hb,sub_zero] using high)
  rw [as_slope]
  simpa only [bot_sup_eq,hb,sub_zero] using sat

end
end Erdos366.Product
