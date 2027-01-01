import Y69Single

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

variable {g' : ℝ → ℝ}

theorem mono_multi (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E]
    {P Q : BProbe Z.series I (T Z n)} (h : P ≤ Q) :
    multi Z E P ≤ multi Z E Q := by
  apply BProbe.le_iff.mpr
  intro Ω x hx
  obtain ⟨ht,hx⟩ := (has_multi Z).mp hx
  exact (has_multi Z).mpr ⟨ht,fun i => (hx i).mono (BProbe.raw_mono h)⟩

theorem join_multi (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E]
    (P Q : BProbe Z.series I (T Z n)) :
    multi Z E (P ⊔ Q) = multi Z E P ⊔ multi Z E Q := by
  refine le_antisymm (BProbe.le_iff.mpr ?_)
    (sup_le (mono_multi Z E le_sup_left) (mono_multi Z E le_sup_right))
  intro Ω x hx
  rw [BProbe.raw_sup,World.has_sup,has_multi,has_multi] at hx
  refine (has_multi Z).mpr ⟨hx.1.1,fun i => ?_⟩
  rw [BProbe.raw_sup,World.has_sup]
  exact ⟨hx.1.2 i,hx.2.2 i⟩

theorem join_fit (hf : Fits Z n f) (hg : Fits Z n g') : Fits Z n (f ⊔ g') := by
  refine ⟨hf.win.sup hg.win,fun r hr => ?_⟩
  change r * (max (f r) (g' r) - 0) ≤ _
  rcases le_total (f r) (g' r) with h|h
  · rw [max_eq_right h]; exact hg.energy r hr
  · rw [max_eq_left h]; exact hf.energy r hr

theorem join_master (I : Sector) (hf : Fits Z n f) (hg : Fits Z n g') :
    master Z I (join_fit hf hg) = master Z I hf ⊔ master Z I hg := by
  apply (BProbe.pull_inj _ (Eventually.of_forall (onto Z n))).mp
  apply BProbe.raw_injective
  rw [BProbe.pull_sup,BProbe.raw_sup,recover,recover,recover,Z.win_sup hf.win.toRadial hg.win.toRadial]
  rfl

theorem integrable0 (hf : Window 0 f) : Integrable f logHaar := by
  simpa using hf.logIntegrable

theorem integral_join (hf : Window 0 f) (hg : Window 0 g')
    (hd : ∀ r, 0 < r → min (f r) (g' r) = 0) :
    (∫ r, (f ⊔ g') r ∂logHaar) = (∫ r, f r ∂logHaar) + ∫ r, g' r ∂logHaar := by
  rw [← integral_add (integrable0 hf) (integrable0 hg)]
  apply integral_congr_ae
  filter_upwards [logHaar_ae_pos] with r hr
  change max (f r) (g' r) = f r + g' r
  simpa only [hd r hr, add_zero] using max_add_min (f r) (g' r)

end
end Erdos366.Cyclic
