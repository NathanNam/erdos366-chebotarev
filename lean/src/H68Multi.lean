import H68Master

namespace Erdos366.Raise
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
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob Erdos366.Tile

variable (Z) (E : Type) [Field E] [NumberField E] {s : ℝ}

/-- Raising a common floor commutes with the simultaneous basis readings. -/
theorem cool_multi (P : BProbe Z.series I (T Z n)) (hs : 0 ≤ s) :
    (multi Z E P).cool s = multi Z E (P.cool s) := by
  apply BProbe.raw_injective
  suffices hh : ((multi Z E P).cool s).raw.shift (up s) =
      (multi Z E (P.cool s)).raw.shift (up s) by
    exact le_antisymm (Probe.shift_le_shift_iff.mp hh.le) (Probe.shift_le_shift_iff.mp hh.ge)
  rw [BProbe.shift_cool _ hs]
  change _ = (overBlock Z E (P.cool s)).shift _
  rw [overBlock,← pull_shift_zero,shift_pi,BProbe.shift_cool _ hs]
  apply le_antisymm <;> apply Probe.le_iff.mpr <;> intro W x hx
  · rw [World.has_pull,World.has_pi] at hx
    rw [World.has_sup,has_multi]
    exact ⟨⟨hx.1.mono (Probe.tap_mono (by simp [hs])),
      fun i => (World.has_sup.mp (hx.2 i)).1⟩,hx.1⟩
  · rw [World.has_sup,has_multi] at hx
    rw [World.has_pull,World.has_pi]
    exact ⟨hx.2, fun i => World.has_sup.mpr
      ⟨hx.1.2 i,hx.2.post_tap (fun _ x => (Over.proj i) x)⟩⟩

end
end Erdos366.Raise
