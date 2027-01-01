import OAI.NumberTheory.Beal.Jets.Tap
import OAI.NumberTheory.Beal.Segre.Labels
import Mathlib.FieldTheory.Finite.GaloisField
import OAI.NumberTheory.Beal.ProbeCalculus.Push

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val

def reduce (n : ℕ) (j : Z.ι) : W p n (Z.R j) →+ T Z n j :=
  (W.map (Red.mk p)).toAddMonoidHom

omit [Z.WindowLaws] in
theorem onto (n : ℕ) (j : Z.ι) : Function.Surjective (reduce Z n j) :=
  W.map_surj _ (Red.surj _)

structure Fits (_Z : ScaledModel v κ) (n : ℕ) (f : ℝ → ℝ) : Prop where
  win : Window 0 f
  energy : ∀ r, 0 < r → r * (f r - 0) ≤ κ * (Real.log p / (p : ℝ)^n)

variable {n : ℕ}

def raw (n : ℕ) (I : Sector) (f : ℝ → ℝ) : Probe Z.series I (T Z n) :=
  (Z.win I (W.shape p n) 0 f).push (reduce Z n)

theorem descend (h : Fits Z n f) (I : Sector) :
    (raw Z n I f).pull 0 (reduce Z n) = Z.win I (W.shape p n) 0 f := by
  have hf := Z.tap_le_win_zero (S := W.shape p n) (I := I) h.win.toRadial
  refine le_antisymm (Probe.pull_push_le (onto Z n) hf) (Probe.le_iff.mpr fun Ω x hx => ?_)
  obtain ⟨ht,hy⟩ := World.has_pull.mp hx
  obtain ⟨y,hy,he⟩ := (World.has_push (onto Z n)).mp hy
  have hz : ∀ j ω, reduce Z n j ((x-y) j ω) = 0 := fun j ω => by
    rw [Pi.sub_apply,Pi.sub_apply,map_sub,sub_eq_zero]
    exact congrFun (congrFun he.symm j) ω
  have hd := Z.has_view_witt_kernel (c := .full I) (Ω := Ω) h.win.toRadial h.energy
    (by rw [up_zero]; exact ht.sub (hy.mono hf)) (z := x-y) hz
  rw [Z.view_full] at hd
  have hxy := hd.add hy
  rw [sub_add_cancel] at hxy
  exact hxy

theorem above (h : Fits Z n f) (I : Sector) : Probe.tap 0 ≤ raw Z n I f :=
  Probe.tap_le_push (onto Z n) (Z.tap_le_win_zero h.win.toRadial)

theorem mass (h : Fits Z n f) (I : Sector) :
    (raw Z n I f).len = BProbe.scale Z.U I (n * ∫ r, f r ∂logHaar) := by
  rw [← Probe.cap_zero,← Probe.cap_pull_of_surjective (reduce Z n) _
    (above Z h I) (Eventually.of_forall (onto Z n)),descend Z h,Z.win_cap_zero h.win,
    BProbe.scale_apply]
  change Asymptotic.const Z.U (Nat.card (Fin n) * I.mass * _) = _
  rw [Nat.card_fin,mul_comm _ I.mass,mul_assoc]

def master (I : Sector) (h : Fits Z n f) : BProbe Z.series I (T Z n) where
  raw := raw Z n I f
  floor := above Z h I
  bd := ⟨_,(mass Z h I).le⟩

theorem capacity (I : Sector) (h : Fits Z n f) :
    (master Z I h).cap = n * ∫ r, f r ∂logHaar := by
  apply BProbe.scale_inj Z.U I
  rw [BProbe.scale_cap]
  exact mass Z h I

end
end Erdos366.Columns
