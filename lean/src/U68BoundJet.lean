import T68Tap
import S14Single

namespace Erdos366.Product
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open Set Filter MeasureTheory NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open Erdos366.Columns Erdos366.Action Erdos366.Cyclic Erdos366.Rho
open Erdos366.Sep Erdos366.Tile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (I : Sector)
variable {D : Type} [Finite D] [Nonempty D] {t : ℝ}
local notation "p" => v.resPrime.val

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
variable (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
variable {n j J L m : ℕ} {b : Set ℝ} {f : ℝ → ℝ}
local notation "G" => branchOf (v := v) ι σ

/-- A full-band jet has the same upper bound for every fixed argument.
No restriction to a single coordinate or assumption on the lift is used. -/
theorem jet_ub (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hl : J+n-1 ≤ L)
    (hm : L < m) (hj : j ≤ J) (hb : IsBand b)
    (hi : SimpleBand ((p:ℝ)^(Tile.place G).f) b)
    (hu : ∀ᵐ z ∂logHaar, ∃ i : ℤ, ((p:ℝ)^(Tile.place G).f)^i*z ∈ b)
    (hf : Window 0 f) (hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0)
    (hc : ∀ᵐ z ∂logHaar, z ∈ b → f z = t)
    (he : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ top v.resPrime n L m)
    (w : Z.ι → D → ModO E (p^L)) :
    ((arithmetic Z I ι σ 0 j L m f).read w : Read Z.series (fun _ => Env.atom I D)).UB ⊥
      (Asymptotic.const Z.U (I.mass * t * (j * Real.log ((p:ℝ)^(Tile.place G).f)))) := by
  have hc' := Sep.single Z I ι σ (PPlace.ofHom v.resPrime G) 0
    hκ hJ hn hl hm hj hb hi hf hs he
  rw [Tile.full_area (v := v) G hb hi hu hc,BProbe.scale_apply,up_zero] at hc'
  have ha : Probe.tap 0 ≤ arithmetic Z I ι σ 0 j L m f := by
    rw [arithmetic,literalJet,up_zero]
    exact Probe.tap_le_pull _ _ _
  have ht : ∀ᶠ i in Z.U, (Env.atom I D).Typed I (w i) :=
    Eventually.of_forall fun _ => Env.typed_atom
  have h := Probe.read_ub_bot ht (arithmetic Z I ι σ 0 j L m f)
  rw [Probe.defect_tap_right ha,hc'] at h
  convert h using 2
  ring

theorem jet_ub_card (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hl : J+n-1 ≤ L)
    (hm : L < m) (hj : j ≤ J) (hb : IsBand b)
    (hi : SimpleBand ((p:ℝ)^(Tile.place G).f) b)
    (hu : ∀ᵐ z ∂logHaar, ∃ i : ℤ, ((p:ℝ)^(Tile.place G).f)^i*z ∈ b)
    (hf : Window 0 f) (hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0)
    (hc : ∀ᵐ z ∂logHaar, z ∈ b → f z = t)
    (he : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ top v.resPrime n L m)
    (w : Z.ι → D → ModO E (p^L)) :
    ((arithmetic Z I ι σ 0 j L m f).read w : Read Z.series (fun _ => Env.atom I D)).UB ⊥
      (Asymptotic.const Z.U (I.mass * t * Real.log (Nat.card (Alphabet G j)))) := by
  rw [alphabet_card,Nat.cast_pow,Nat.cast_pow,Real.log_pow _ j]
  exact jet_ub Z I ι σ hκ hJ hn hl hm hj hb hi hu hf hs hc he w

end
end Erdos366.Product
