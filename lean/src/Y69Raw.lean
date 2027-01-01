import Y69Limit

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

/-- Tensor master computed directly from the original height, before any
pointwise choice of bounded representative. -/
def unshifted (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E]
    (n m : ℕ) (I : Sector) (f : ℝ → ℝ) :
    Probe Z.series I (fun j => Over E (T Z n j)) :=
  (Probe.pi (fun _ : Over.Ix E => raw Z n I (zoomed v.resPrime κ m f))).pull 0
    (fun _ => Over.equiv.toAddMonoidHom)

theorem unshifted_ae (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E]
    (n m : ℕ) (I : Sector) (hκ : 0 < κ) {k : ℝ → ℝ}
    (hf : Window 0 f) (hk : Window 0 k) (he : f =ᵐ[logHaar] k) :
    unshifted Z E n m I f = unshifted Z E n m I k := by
  have hd := div_pos (pow_pos (one_pos.trans (prime_gt v.resPrime)) m) hκ
  have hr : raw Z n I (zoomed v.resPrime κ m f) = raw Z n I (zoomed v.resPrime κ m k) := by
    unfold raw
    exact congrArg (fun W => Probe.push W (reduce Z n))
      (Z.win_congr_ae (hf.dilate hd).toRadial (hk.dilate hd).toRadial
        ((logHaar_mul hd).quasiMeasurePreserving.ae_eq_comp he))
  unfold unshifted
  rw [hr]

theorem clipped (hb : IsBand b) (hx : 0 ≤ X)
    (hf : Window 0 f) (hs : ∀ᵐ u ∂logHaar, u ∉ b → f u = 0)
    (he : ∀ᵐ u ∂logHaar, u ∈ b → u * f u ≤ X) :
    ∃ k, Window 0 k ∧ (∀ r, 0 < r → k r ≤ level b X r) ∧ f =ᵐ[logHaar] k := by
  refine ⟨_,hf.inf (level_window hb hx),fun _ _ => min_le_right _ _,?_⟩
  filter_upwards [hs,he,logHaar_ae_pos] with r hr hr' hp
  apply (min_eq_left _).symm
  by_cases h : r ∈ b
  · rw [level,indicator_of_mem h,le_div_iff₀ hp,mul_comm]
    exact hr' h
  · rw [level,indicator_of_notMem h,hr h]

theorem band_area (hb : IsBand b) (hs : ∀ᵐ u ∂logHaar, u ∉ b → f u = 0) :
    (∫ r, f r ∂logHaar) = ∫ r in b, f r ∂logHaar := by
  rw [← integral_indicator hb.measurable]
  apply integral_congr_ae
  filter_upwards [hs] with r hr
  by_cases h : r ∈ b
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h,hr h]

end
end Erdos366.Cyclic
