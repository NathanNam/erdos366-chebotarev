import R68Compatibility

namespace Erdos366.Tile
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
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Jets Erdos366.Action Erdos366.Cyclic Erdos366.Rho
variable {E : Type} [Field E] [NumberField E] {n L l m j r : ℕ} {b : Set ℝ}
variable {X x : ℝ} {u : Tilt v.resPrime}

variable (Z : ScaledModel v κ) (I : Sector) {f : ℝ → ℝ} {t : ℝ}

/-- At every precision the quotient of the Witt window is bounded by
the same tap. A set section suffices to lift a tapped value. -/
theorem raw_upper (n : ℕ) (hf : Window 0 f) (ht : 0 ≤ t)
    (hf' : ∀ᵐ z ∂logHaar, f z ≤ t) :
    raw Z n I f ≤ Probe.tap (up t) := by
  have h : Z.win I (W.shape p n) 0 f ≤ Probe.tap (up t) :=
    (Z.win_mono_ae hf.toRadial (.const t) ht hf').trans Z.win_const.le
  apply Probe.le_iff.mpr
  intro Ω x hx
  refine (World.has_push (onto Z n)).mpr ⟨_,
    (hx.post_tap (fun i => Function.surjInv (onto Z n i))).mono h,?_⟩
  funext i ω
  exact Function.surjInv_eq (onto Z n i) (x i ω)

/-- The same tap supplies all coordinates of the tensor master. -/
theorem unshifted_upper (E : Type) [Field E] [NumberField E] (n m : ℕ)
    (hκ : 0 < κ) (hf : Window 0 f) (ht : 0 ≤ t)
    (hf' : ∀ᵐ z ∂logHaar, f z ≤ t) :
    unshifted Z E n m I f ≤ Probe.tap (up t) := by
  have hd := div_pos (pow_pos (one_pos.trans (prime_gt v.resPrime)) m) hκ
  have he : ∀ᵐ z ∂logHaar, zoomed v.resPrime κ m f z ≤ t :=
    (logHaar_mul hd).quasiMeasurePreserving.ae hf'
  have hr := raw_upper Z I n (hf.dilate hd) ht he
  apply Probe.le_iff.mpr
  intro Ω x hx
  refine World.has_pull.mpr ⟨hx.mono (Probe.tap_mono (by simp [ht])),World.has_pi.mpr ?_⟩
  intro r
  exact (hx.post_tap (fun _ y => Over.equiv y r)).mono hr

end
end Erdos366.Tile
