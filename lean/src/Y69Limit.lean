import Y69GridApprox
import Y69Step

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

include B in
theorem fits_under (hx : X ∈ Icc 0 (ceiling v.resPrime (l+1) m))
    (hf : Window 0 f) (hf' : ∀ r, 0 < r → f r ≤ level b X r) :
    Fits Z (l+1) (zoomed v.resPrime κ m f) := by
  refine ⟨hf.dilate (dilation B), fun r hr => ?_⟩
  exact (mul_le_mul_of_nonneg_left (sub_le_sub (hf' _ (mul_pos (dilation B) hr)) (le_refl (0:ℝ))) hr.le).trans ((fit B hx).energy r hr)

theorem integral_round {k : ℝ → ℝ} (hb : IsBand b)
    (hf : Window 0 f) (hk : Window 0 k) {ε : ℝ} (he : 0 < ε)
    (h : ∀ r, 0 < r → f r ≤ k r + level b ε r) :
    (∫ r, f r ∂logHaar) ≤ (∫ r, k r ∂logHaar) + ε * width b := by
  have ht := integrable0 (level_window hb he.le)
  rw [← area hb,← integral_add (integrable0 hk) ht]
  exact integral_mono_ae (integrable0 hf) ((integrable0 hk).add ht) (logHaar_ae_pos.mono h)

theorem limit_realizes (I : Sector) (hu : u ≠ 0)
    (hx : 0 < nu v.resPrime u) (hc : nu v.resPrime u ≤ ceiling v.resPrime (l+1) m)
    (hr : 0 ≤ rate) (h : Dual v.resPrime (l+1) α β rate (nu v.resPrime u))
    (hf : Window 0 f) (hf' : ∀ r, 0 < r → f r ≤ level b (nu v.resPrime u) r) :
    Realizes (action Z E (l+1) m) α β (pack E I (fits_under B ⟨hx.le,hc⟩ hf hf'))
      (rate * ∫ r, f r ∂logHaar) := by
  apply closed _ _ _ ((Fintype.card (Over.Ix E):ℝ) * ((↑(l+1:ℕ):ℝ) * width b))
    (rate * width b)
  intro ε he
  obtain ⟨k,hk,hlo,hhi⟩ := approximate hu hx B.band hf hf' he
  obtain ⟨wk,fk,hrk⟩ := step_realizes (Z := Z) I B.pos B.more hc h hk
  have hi := integral_round B.band hf wk he hhi
  refine ⟨pack E I fk,mono_multi Z E (fit_mono Z I fk _ (fun r hr' => hlo _ (mul_pos (dilation B) hr'))),
    _,hrk,?_,?_,?_⟩
  · rw [pack_cap E I B.pos,pack_cap E I B.pos]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (l+1)))
      (Nat.cast_nonneg (Fintype.card (Over.Ix E)))).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left hi hr).trans_eq (by ring)
  · exact mul_le_mul_of_nonneg_left
      (integral_mono_ae (integrable0 wk) (integrable0 hf) (logHaar_ae_pos.mono hlo)) hr

end
end Erdos366.Cyclic
