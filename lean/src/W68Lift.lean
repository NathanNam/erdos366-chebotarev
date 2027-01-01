import W68BackWin
import W68Coordinate
import W68Image

namespace Erdos366.First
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

variable (Z) (I : Sector)
variable (φ : ∀ i, ModO E (v.resPrime.val^L) →+ Out Z L i)
variable (a : ℝ) (Ω : World Z.series) (x : Ω.Val (fun _ => ModO E (v.resPrime.val^L)))

theorem exists_lift (ht : Ω.Has (Probe.tap (up a) : Probe Z.series I _) x) :
    ∃ y : Ω.Val Z.R, Ω.Has (Probe.tap (up a) : Probe Z.series I _) y ∧
      ∀ i ω, Red.mk (v.resPrime.val^L) (y i ω) = φ i (x i ω) := by
  choose t ht' using fun (i : Z.ι) (z : ModO E (v.resPrime.val^L)) => Red.surj (v.resPrime.val^L) (φ i z)
  obtain ⟨h₁,h₂⟩ := World.has_tap.mp ht
  exact ⟨fun i ω => t i (x i ω),(World.has_tap (X := Z.R)).mpr ⟨h₁.map t,h₂.map t⟩,fun _ _ => ht' _ _⟩

theorem any_lift (hκ : 0 < κ) (hn : 1 ≤ n) (hl : n ≤ L)
    (hb : IsBand b) (hf : Admissible b (top v.resPrime n L m) f)
    (ht : Ω.Has (Probe.tap (up a) : Probe Z.series I _) x) (y : Ω.Val Z.R)
    (hy : Ω.Has (Probe.tap (up a) : Probe Z.series I _) y)
    (he : ∀ᶠ i in Z.U, ∀ ω, Red.mk (v.resPrime.val^L) (y i ω) = φ i (x i ω)) :
    Ω.Has ((firstWin Z I L f φ).shift (up a)) x ↔
      Ω.Has (Z.win I .id a (fun r => a + f (r/κ))) y := by
  have e := congrArg (fun P => P.shift (up a)) (ordinary_back Z I hκ hn hl hb hf)
  rw [Probe.shift_pull,zero_add,Z.win_shift (scaled_window hκ hf.1).toRadial,zero_add] at e
  simp_rw [add_comm (f _) a] at e
  rw [firstWin,Probe.shift_pull,zero_add,← e,World.has_pull,World.has_pull,
    and_iff_right ht,and_iff_right hy]
  exact ⟨fun h => h.congr (he.mono fun i hi => (funext hi).symm),
    fun h => h.congr (he.mono fun i hi => funext hi)⟩

end
end Erdos366.First
