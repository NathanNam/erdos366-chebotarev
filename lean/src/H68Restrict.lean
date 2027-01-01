import T68Source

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

variable (Z) (I : Sector) {S : Sector}

theorem restrict_master (h : S ≤ I) (hf : Fits Z n f) :
    (master Z I hf).raw.res S = (master Z S hf).raw := by
  have h₀ : Probe.tap 0 ≤ (master Z I hf).raw.res S := by
    rw [← Probe.res_tap (I := I) 0 h]
    exact Probe.res_mono h (master Z I hf).floor
  apply (Probe.pull_eq_iff_of_surjective _ h₀ (master Z S hf).floor
    (Eventually.of_forall (onto Z n))).mp
  rw [← Probe.res_pull _ _ _ h,← BProbe.raw_pull,← BProbe.raw_pull,
    recover,recover,Z.win_res hf.win.toRadial h]

theorem restrict_multi (E : Type) [Field E] [NumberField E] (h : S ≤ I)
    (P : BProbe Z.series I (T Z n)) (Q : BProbe Z.series S (T Z n))
    (hP : P.raw.res S = Q.raw) :
    (multi Z E P).raw.res S = (multi Z E Q).raw := by
  apply le_antisymm <;> apply Probe.le_iff.mpr <;> intro W x hx
  · rw [has_multi,World.has_tap] at hx
    rw [World.has_res h,has_multi,World.has_tap]
    refine ⟨hx.1.1,⟨hx.1.1.mono h,hx.1.2⟩,fun i => ?_⟩
    have hi := hx.2 i
    rw [← hP,World.has_res h] at hi
    exact hi.2
  · rw [World.has_res h,has_multi,World.has_tap] at hx
    rw [has_multi,World.has_tap]
    refine ⟨⟨hx.1,hx.2.1.2⟩,fun i => ?_⟩
    rw [← hP,World.has_res h]
    exact ⟨hx.1.map (fun _ z => Over.proj i z),hx.2.2 i⟩

end
end Erdos366.Raise
