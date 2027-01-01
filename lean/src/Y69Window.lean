import Y69Raw

namespace Erdos366.Cyclic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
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
variable {E : Type} [Field E] [NumberField E] {n l m j k : ℕ} {b : Set ℝ}
variable {Z} (B : Frame Z (l+1) m b)
variable {s t : ℤ} {g h : Fontaine.Branch v.resPrime E}
variable {u d : Tilt v.resPrime}

variable {α β : (prism v.resPrime).R E} {rate X : ℝ}

theorem tensor_shift (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E]
    (n m : ℕ) (I : Sector) (f : ℝ → ℝ) (a : Plane) :
    (unshifted Z E n m I f).shift a =
      (Probe.pi (fun _ : Over.Ix E => (raw Z n I (zoomed v.resPrime κ m f)).shift a)).pull a
        (fun _ => Over.equiv.toAddMonoidHom) := by
  rw [unshifted,← pull_shift_zero,shift_pi]

include B in
theorem window_at (I : Sector) (a : ℝ) (hx : X ∈ Icc 0 (ceiling v.resPrime (l+1) m))
    (hf : Window 0 f) (hs : ∀ᵐ r ∂logHaar, r ∉ b → f r = 0)
    (he : ∀ᵐ r ∂logHaar, r ∈ b → r * f r ≤ X) :
    ((raw Z (l+1) I (zoomed v.resPrime κ m f)).shift (up a)).pull (up a) (reduce Z (l+1)) =
      Z.win I (W.shape p (l+1)) a (fun r => zoomed v.resPrime κ m f r + a) := by
  obtain ⟨k,hk,hb,heq⟩ := clipped B.band hx.1 hf hs he
  have hd := dilation B
  have hh : Z.win I (W.shape p (l+1)) 0 (zoomed v.resPrime κ m f) =
      Z.win I (W.shape p (l+1)) 0 (zoomed v.resPrime κ m k) :=
    Z.win_congr_ae (hf.dilate hd).toRadial (hk.dilate hd).toRadial
      ((logHaar_mul hd).quasiMeasurePreserving.ae_eq_comp heq)
  have hr : raw Z (l+1) I (zoomed v.resPrime κ m f) = raw Z (l+1) I (zoomed v.resPrime κ m k) :=
    congrArg (fun W => Probe.push W (reduce Z (l+1))) hh
  rw [pull_shift_zero,hr,descend Z (fits_under B hx hk hb) I,← hh]
  change (Z.win I (W.shape p (l+1)) 0
    (fun r => f (((p:ℝ)^m / κ)*r))).shift (up a) = _
  rw [Z.win_shift (hf.dilate hd).toRadial,zero_add]
  rfl

end
end Erdos366.Cyclic
