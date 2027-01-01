import X68Source

namespace Erdos366.Gate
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

variable {I₁ I₂ O : Sector} {C : Cut} {s t : Set ℝ}
  {h : ℝ → ℝ} {a : ℝ} {j₁ j₂ : ℕ}

/-- Truncate the representative on a bounded frequency set and at the
common pointwise energy cap. The set may include small radii. -/
def crop (s : Set ℝ) (X : ℝ) (F : ℝ → ℝ) (r : ℝ) := min (F r) (level s X r)

variable {B : ℝ} {f' : ℝ → ℝ}

theorem crop_window (hf : Radial 0 f) (hm : MeasurableSet s) (hB : s ⊆ Iic B)
    (hX : 0 ≤ X) : Window 0 (crop s X f) := by
  refine ⟨hf.of_le (hf.measurable.min ((measurable_const.div measurable_id').indicator hm))
    (fun r hr => le_min (hf.le hr) ?_) (fun _ _ => min_le_left ..),?_⟩
  · by_cases h : r ∈ s
    · rw [level,indicator_of_mem h]
      exact div_nonneg hX hr.le
    rw [level,indicator_of_notMem h]
  · filter_upwards [eventually_gt_atTop B,eventually_gt_atTop (0:ℝ)] with r hr hp
    have h : r ∉ s := fun e => hr.not_ge (hB e)
    rw [crop,level,indicator_of_notMem h,min_eq_right (hf.le hp)]

theorem crop_ae (hf : Admissible b X f) (hsub : b ⊆ s) (he : f =ᵐ[logHaar] f')
    (hX : 0 ≤ X) : f =ᵐ[logHaar] crop s X f' := by
  filter_upwards [logHaar_ae_pos,he,hf.2.1,hf.2.2] with r hr hr' ho hd
  rw [crop,← hr',eq_comm,min_eq_left_iff]
  by_cases hs : r ∈ b
  · rw [level,indicator_of_mem (hsub hs),le_div_iff₀ hr,mul_comm]
    exact hd hs
  rw [ho hs,level]
  by_cases hi : r ∈ s
  · rw [indicator_of_mem hi]
    exact div_nonneg hX hr.le
  rw [indicator_of_notMem hi]

theorem crop_fits (Z : ScaledModel v κ) (hκ : 0 < κ) (hL : 0 < L) (hm : L < m)
    (hs : MeasurableSet s) (hB : s ⊆ Iic B) (h : Radial 0 f) (n : ℕ) :
    Fits Z L (zoomed v.resPrime κ m (crop s (top v.resPrime n L m) f)) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  refine fits_energy Z hκ hm (X := top v.resPrime n (l+1) m)
    ⟨top_nonneg _ _ _ _,by rw [top_min]; exact min_le_right ..⟩
    (crop_window h hs hB (top_nonneg _ _ _ _)) ?_
  intro r hr
  exact (mul_le_mul_of_nonneg_left (min_le_right ..) hr.le).trans
    (level_energy s (top_nonneg _ _ _ _) _ hr)

end
end Erdos366.Gate
