import M68Energy
import M68Crop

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

/-- The source tests the output band, never an enlarged angle interval. -/
def Left (I₁ I₂ O : Sector) (b : Set ℝ) (f h : ℝ → ℝ) : Prop :=
  ∀ u v, Shares I₁ I₂ O u v → ∀ r ∈ b, r*h r ≤ (u*r)*f (u*r)

theorem crop_energy {B : ℝ} (hs : Between I₁ I₂ O)
    (hf : Radial 0 f) (hB : b ⊆ Iic B) (hX : 0 ≤ X)
    (he : Left I₁ I₂ O b f h) :
    EnergyLe I₁ I₂ O (crop (Iic B) X f) (fun _ => 0) (crop b X h) := by
  apply (energy_iff hs).mpr
  intro u v hu r hr
  have h₁ := mul_pos hu.1 hr
  by_cases hb : r ∈ b
  · have hh : u*r ∈ Iic B :=
      (mul_le_of_le_one_left hr.le (by linarith [hu.2.1,hu.2.2.1])).trans (hB hb)
    rw [crop,crop,level,level,indicator_of_mem hb,indicator_of_mem hh,
      mul_min_of_nonneg _ _ hr.le,mul_min_of_nonneg _ _ h₁.le,
      mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ h₁.ne']
    exact min_le_min (he u v hu r hb) le_rfl
  · have h₀ : crop b X h r ≤ 0 := by
      rw [crop,level,indicator_of_notMem hb]
      exact min_le_right ..
    refine (mul_nonpos_of_nonneg_of_nonpos hr.le h₀).trans
      (mul_nonneg h₁.le (le_min (hf.le h₁) ?_))
    by_cases hx : u*r ∈ Iic B
    · rw [level,indicator_of_mem hx]
      exact div_nonneg hX h₁.le
    rw [level,indicator_of_notMem hx]

theorem flat_left {u v a : ℝ} (hb : IsBand b)
    (he : ∀ w z, Shares I₁ I₂ O w z → ∀ r ∈ b,
      w*r ∈ s ∧ u-a ≤ w*(v-a)) :
    Left I₁ I₂ O b (rise 0 (v-a) s) (rise 0 (u-a) b) := by
  intro w z hw r hr
  obtain ⟨hs,hd⟩ := he w z hw r hr
  obtain ⟨l,hl,hl'⟩ := hb.lower
  have hp : 0 < r := hl.trans_le (hl' hr)
  rw [rise_of_mem _ _ hr,rise_of_mem _ _ hs,mul_comm w r,mul_assoc]
  exact mul_le_mul_of_nonneg_left (max_le (mul_nonneg hw.1.le (le_max_left _ _))
    (hd.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hw.1.le))) hp.le

end
end Erdos366.Gate
