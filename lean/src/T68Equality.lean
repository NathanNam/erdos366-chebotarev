import T68Descent
import T68Tap
import S14Single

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
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}
open Erdos366.Frob

variable (Z) (I : Sector) [IsGalois ℚ E] (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
local notation "G₀" => (branchOf (v := v) ι σ)

theorem at_zero {t : ℝ} (ht : 0 ≤ t)
    (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hl : J+n-1 ≤ L) (hm : L < m)
    (hj : j ≤ J) (hb : IsBand b) (hi : SimpleBand ((p:ℝ)^(place G₀).f) b)
    (hu : ∀ᵐ z ∂logHaar, ∃ i : ℤ, ((p:ℝ)^(place G₀).f)^i*z ∈ b)
    (hf : Window 0 f) (hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0)
    (hc : ∀ᵐ z ∂logHaar, z ∈ b → f z = t)
    (hd : ∀ᵐ z ∂logHaar, z ∈ b → z*f z ≤ Real.log p / (place G₀).e) :
    baseJet Z I L m (monomial v.resPrime G₀ j) f =
      pullTap Z I G₀ (in_range G₀ (show j ≤ L by omega)) 0 t := by
  have hjL := in_range G₀ (show j ≤ L by omega)
  have htop : ∀ᵐ z ∂logHaar, f z ≤ t := by
    filter_upwards [hs,hc] with z hz hz'
    by_cases h : z ∈ b
    · exact (hz' h).le
    · exact (hz h).le.trans ht
  have he : ∀ᵐ z ∂logHaar, z*f z ≤ Real.log p / (place G₀).e := by
    filter_upwards [hs,hd] with z hz hz'
    by_cases h : z ∈ b
    · exact hz' h
    · rw [hz h,mul_zero]
      exact div_nonneg (log_prime_pos _).le (Nat.cast_nonneg _)
  obtain ⟨F,_,hF,hpull⟩ := descent Z I G₀ hκ hm (by omega) hjL hf he ht htop
  apply Probe.eq_of_len
  · rw [← hpull,pullTap,up_zero]
    exact Probe.pull_mono _ hF
  · have ha := single Z I ι σ (PPlace.ofHom v.resPrime G₀) 0 hκ hJ hn hl hm hj hb hi hf hs
      (he.mono fun _ h _ => h.trans (low_bound G₀ hn L m))
    rw [arithmetic,base_shift,up_zero,Probe.shift_zero,Probe.cap_zero,
      full_area G₀ hb hi hu hc] at ha
    exact ha.trans (tap_size Z I G₀ hjL ht).symm

end
end Erdos366.Tile
