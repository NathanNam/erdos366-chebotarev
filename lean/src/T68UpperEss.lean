import T68Upper
import Mathlib.MeasureTheory.Function.EssSup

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

variable [IsGalois ℚ E]

/-- Spectral 6794–6795. The actual essential supremum is taken over
the top, which includes the floor a outside the occupied band. -/
theorem upper_essSup (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (a : ℝ) (j L m : ℕ) (hκ : 0 < κ) (hf : Window 0 f) :
    arithmetic Z I ι σ a j L m f ≤ Probe.tap (up (essSup (fun z => a + f z) logHaar)) := by
  let T := essSup (fun z => a + f z) logHaar
  obtain ⟨M,hM⟩ := hf.bdd
  have hb : ∀ᵐ z ∂logHaar, a + f z ≤ T := ae_le_essSup
    ⟨a+M,logHaar_ae_pos.mono fun z hz => add_le_add_right (hM z hz) a⟩
  have : NeZero logHaar := by
    have h : 0 < logHaar (Ico 1 2) := by
      rw [logHaar_Ico zero_lt_one zero_lt_two,Real.log_one,sub_zero]
      exact ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)
    exact ⟨fun he => by simp [he] at h⟩
  obtain ⟨z,hz,hpos⟩ := (hb.and logHaar_ae_pos).exists
  have ht : 0 ≤ T - a := sub_nonneg.mpr ((le_add_of_nonneg_right (hf.le hpos)).trans hz)
  have he : ∀ᵐ z ∂logHaar, f z ≤ T - a := hb.mono fun _ h => le_sub_iff_add_le'.mpr h
  have h := upper Z I ι σ a j L m hκ hf ht he
  rwa [add_sub_cancel] at h

end
end Erdos366.Tile
