import W68Source

namespace Erdos366.Scale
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

variable (Z) (E : Type) [Field E] [NumberField E]

theorem tensor_pull (P : BProbe Z.series I (T Z L)) (z : ∀ i, T Z L i) :
    (multi Z E P).pull (mult (fun i => Over.l (z i))) =
      multi Z E (P.pull (mult z)) := by
  apply le_antisymm
  · apply BProbe.le_iff.mpr
    intro Ω x hx
    obtain ⟨ht,hy⟩ := (has_multi Z).mp hx
    refine BProbe.has_pull.mpr ⟨ht,(has_multi Z).mpr ⟨BProbe.tap_map ht _,fun d => ?_⟩⟩
    refine (BProbe.has_pull.mp (hy d)).2.congr (Eventually.of_forall fun i => funext fun ω => ?_)
    exact (Over.proj_l_mul d (z i) (x i ω)).symm
  · apply BProbe.le_iff.mpr
    intro Ω x hx
    obtain ⟨ht,hy⟩ := BProbe.has_pull.mp hx
    refine (has_multi Z).mpr ⟨ht,fun d => BProbe.has_pull.mpr
      ⟨BProbe.tap_map ht (fun _ => Over.proj d),?_⟩⟩
    refine ((has_multi Z).mp hy).2 d |>.congr (Eventually.of_forall fun i => funext fun ω => ?_)
    exact Over.proj_l_mul d (z i) (x i ω)

theorem master_eq (hκ : 0 < κ) (I : Sector) (hu : u ≠ 0)
    (h : Fits Z L (zoomed v.resPrime κ m f))
    (h' : Fits Z L (zoomed v.resPrime κ m (fun x => max 0 (f x - nu v.resPrime u / x)))) :
    (action Z E L m).star (cutoff v.resPrime ((prism v.resPrime).R E) u)
      (pack E I h) = pack E I h' := by
  have he : (master Z I h).pull (mult (coeff Z L m u)) = master Z I h' := by
    apply pull_bracket Z hκ I _ _ (sharp_norm _ _ _) (sharp_ne _ _ hu)
    intro x hx
    unfold zoomed
    have hp : 0 < (p:ℝ) := one_pos.trans (prime_gt _)
    rw [sharp_height v.resPrime m]
    field_simp
  unfold pack
  rw [← he,← tensor_pull,Coeff.star]
  apply BProbe.pull_congr
  filter_upwards [left_action Z E L m u] with i hi x
  rw [Coeff.act_apply,hi]
  rfl

end
end Erdos366.Scale
