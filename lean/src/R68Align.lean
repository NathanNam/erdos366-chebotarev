import R68Compatibility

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
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}

variable [IsGalois ℚ E]
variable (Z) (I : Sector) (τ : Fontaine.Branch v.resPrime E)

theorem coincident {ι : Type} {U : Ultrafilter ι} {S : Series U}
    {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    (P : Probe S I X) (a : Plane) {b c : ∀ i, X i →+ X i}
    (h : ∀ᶠ i in U, ∀ z, b i z = c i z) :
    P.transfer b (Probe.tap a) = P.transfer c (Probe.tap a) := by
  have hh (Ω : World S) (x : Ω.Val X) :
      Ω.Has (P.transfer b (Probe.tap a)) x ↔ Ω.Has (P.transfer c (Probe.tap a)) x := by
    rw [World.has_transfer,World.has_transfer]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    have he : ∀ᶠ i in U, (fun ω => x i ω - b i (y i ω)) = (fun ω => x i ω - c i (y i ω)) := by
      filter_upwards [h] with i hi using funext fun ω => congrArg (x i ω - ·) (hi _)
    exact ⟨fun ht => ht.congr he,fun ht => ht.congr (he.mono fun _ h => h.symm)⟩
  exact le_antisymm (Probe.le_iff.mpr fun Ω x => (hh Ω x).mpr)
    (Probe.le_iff.mpr fun Ω x => (hh Ω x).mp)

theorem rescale (q : Nat.Primes) (m M : ℕ) (s : ℤ) (hs : (M:ℤ) = (m:ℤ)+s)
    (κ : ℝ) (f : ℝ → ℝ) :
    zoomed q κ M f = zoomed q κ m (fun x => f ((q.val:ℝ)^s*x)) := by
  have hp : (q.val:ℝ) ≠ 0 := (zero_lt_one.trans (prime_gt q)).ne'
  have h : (q.val:ℝ)^M = (q.val:ℝ)^m * (q.val:ℝ)^s := by
    rw [← zpow_natCast,hs,zpow_add₀ hp,zpow_natCast]
  funext r
  unfold zoomed
  rw [h]
  congr 1
  ring

theorem rescale_master (Z : ScaledModel v κ) (I : Sector) (E : Type)
    [Field E] [NumberField E] (n m M : ℕ) (s : ℤ) (hs : (M:ℤ) = (m:ℤ)+s)
    (f : ℝ → ℝ) :
    unshifted Z E n M I f = unshifted Z E n m I (fun r => f ((p:ℝ)^s*r)) := by
  unfold unshifted
  rw [rescale v.resPrime m M s hs]

end
end Erdos366.Rho
