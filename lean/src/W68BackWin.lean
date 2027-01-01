import W68BackDigit
import W68Window

namespace Erdos366.First
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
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
open Erdos366.Jets Erdos366.Action Erdos366.Cyclic Erdos366.Rho
variable {E : Type} [Field E] [NumberField E] {n J L m : ℕ} {b : Set ℝ}
open Erdos366.Sep Erdos366.Raise
variable (I : Sector)

/-- The ordinary window is recovered on pulling the p^L quotient back, even
when the energy bound holds only almost everywhere. -/
theorem ordinary_back (hκ : 0 < κ) (hn : 1 ≤ n) (hl : n ≤ L)
    (hb : IsBand b) (hf : Admissible b (top v.resPrime n L m) f) :
    (lowerWin Z I L f).pull 0 (fun _ => (Red.mk (p^L)).toAddMonoidHom) =
      Z.win I .id 0 (fun r => f (r/κ)) := by
  obtain ⟨_,_,hx,he⟩ := top_value (L := L) (m := m) v.resPrime hn
  rw [he] at hx
  obtain ⟨k,hk,hk',heq⟩ := clipped hb hx.le hf.1 hf.2.1 hf.2.2
  have hd := inv_pos.mpr hκ
  unfold lowerWin
  simp only [div_eq_inv_mul]
  have hae : (fun r => f (κ⁻¹*r)) =ᵐ[logHaar] (fun r => k (κ⁻¹*r)) :=
    (logHaar_mul hd).quasiMeasurePreserving.ae heq
  rw [Z.win_congr_ae (hf.1.dilate hd).toRadial (hk.dilate hd).toRadial hae]
  have h0 := Z.tap_le_win_zero (I := I) (S := .id) (hk.dilate hd).toRadial
  have hsur : ∀ j : Z.ι, Function.Surjective
      (show Z.R j →+ Out Z L j from (Red.mk (p^L)).toAddMonoidHom) :=
    fun _ => Red.surj _
  refine le_antisymm (Probe.pull_push_le hsur h0) (Probe.le_iff.mpr fun Ω x h => ?_)
  obtain ⟨ht,hy⟩ := World.has_pull.mp h
  obtain ⟨y,hy,hxy⟩ := (World.has_push hsur).mp hy
  have hz : ∀ j ω, Red.mk (p^L) ((x-y) j ω) = 0 := fun j ω => by
    rw [Pi.sub_apply,Pi.sub_apply,map_sub,sub_eq_zero]
    exact congrFun (congrFun hxy.symm j) ω
  have energy (r : ℝ) (hr : 0 < r) : r * (k (κ⁻¹ * r) - 0) ≤ κ * (L * Real.log p) := by
    have ht' := mul_pos hd hr
    have hle := (mul_le_mul_of_nonneg_left (hk' _ ht') ht'.le).trans
      (level_energy b hx.le _ ht')
    rw [top_min] at hle
    rw [sub_zero,← inv_mul_le_iff₀ hκ,← mul_assoc]
    exact hle.trans ((min_le_left ..).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hl) (Real.log_pos (prime_gt v.resPrime)).le))
  have hd' := Z.has_view_scalar_kernel (c := .full I) (Ω := Ω) (hk.dilate hd).toRadial energy
    (by rw [up_zero]; exact ht.sub (hy.mono h0)) (z := x-y) hz
  rw [Z.view_full] at hd'
  have h' := hd'.add hy
  rw [sub_add_cancel] at h'
  exact h'

end
end Erdos366.First
