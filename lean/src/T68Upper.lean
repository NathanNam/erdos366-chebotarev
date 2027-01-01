import T68UpperBase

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

/-- Literal probes keep the upper tap through transfer and input pullback. -/
theorem literal_upper (a : ℝ) (L m : ℕ) (α : (prism v.resPrime).R E)
    (hκ : 0 < κ) (hf : Window 0 f) (ht : 0 ≤ t)
    (hf' : ∀ᵐ z ∂logHaar, f z ≤ t) :
    literalJet Z I L m α (up a) f ≤ Probe.tap (up (a+t)) := by
  rw [base_shift,add_comm a t,up_add,← Probe.shift_tap,Probe.shift_le_shift_iff]
  have hh := (Probe.transfer_le ((action Z E L m).act α) (unshifted Z E L m I f)
    (Probe.tap 0)).trans (unshifted_upper Z I E L m hκ hf ht hf')
  apply Probe.le_iff.mpr
  intro Ω x hx
  refine World.has_pull.mpr ⟨hx.mono (Probe.tap_mono (by simp [ht])),?_⟩
  exact (hx.post_tap (fun i x => overLit Z E L i x)).mono hh

variable [IsGalois ℚ E]

/-- Spectral 6794–6795 for every essential upper bound on the height.
This argument needs no energy restriction on the indices. -/
theorem upper (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
    (a : ℝ) (j L m : ℕ) (hκ : 0 < κ) (hf : Window 0 f) (ht : 0 ≤ t)
    (hf' : ∀ᵐ z ∂logHaar, f z ≤ t) :
    arithmetic Z I ι σ a j L m f ≤ Probe.tap (up (a+t)) :=
  literal_upper Z I a L m _ hκ hf ht hf'

end
end Erdos366.Tile
