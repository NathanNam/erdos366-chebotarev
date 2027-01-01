import W68Window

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

theorem scaled_window (hκ : 0 < κ) (hf : Window 0 f) :
    Window 0 (fun z => f (z/κ)) := by
  simpa only [div_eq_inv_mul] using hf.dilate (inv_pos.mpr hκ)

theorem coordinate (hκ : 0 < κ) (hf : Window 0 f) (hm : L ≤ m+1)
    {Ω : World Z.series} {x : Ω.Val (T Z L)}
    (hx : Ω.Has (raw Z L I (zoomed v.resPrime κ m f)) x) :
    Ω.Has (lowerWin Z I L f) (fun i ω => W.late hm (x i ω)) := by
  obtain ⟨y,hy,rfl⟩ := (World.has_push (onto Z L)).mp hx
  have hd := div_pos (pow_pos (one_pos.trans (prime_gt v.resPrime)) m) hκ
  have hw : Window 0 (zoomed v.resPrime κ m f) := hf.dilate hd
  rw [← Z.view_full] at hy
  obtain ⟨z,hz,rfl⟩ := Z.has_trunc_lift hw.toRadial hw.logIntegrable hy hm
  refine (World.has_push (fun _ => Red.surj (p^L))).mpr
    ⟨fun i ω => W.ghost (z i ω),?_,funext fun _ => funext fun _ => (W.late_trunc ..).symm⟩
  rw [← Z.view_full]
  apply Z.has_view_ghost (scaled_window hκ hf).toRadial
  unfold zoomed at hz
  simpa only [Nat.cast_pow,div_mul_eq_mul_div] using hz

theorem scalar_mul (hκ : 0 < κ) (hf : Window 0 f) (a : ∀ i, Out Z L i)
    {Ω : World Z.series} {x : Ω.Val (Out Z L)} (hx : Ω.Has (lowerWin Z I L f) x) :
    Ω.Has (lowerWin Z I L f) (fun i ω => a i * x i ω) := by
  choose t ht using fun i => Red.surj (p^L) (a i)
  obtain ⟨y,hy,rfl⟩ := (World.has_push (fun _ => Red.surj (p^L))).mp hx
  obtain ⟨_,h⟩ := World.has_pull.mp
    (hy.mono (Z.win_pull_bilin_le (scaled_window hκ hf).toRadial Shape.mul t))
  refine (World.has_push (fun _ => Red.surj (p^L))).mpr ⟨_,h,funext fun i => funext fun ω => ?_⟩
  change Red.mk _ (t i * y i ω) = a i * Red.mk _ (y i ω)
  rw [map_mul,ht]

end
end Erdos366.First
