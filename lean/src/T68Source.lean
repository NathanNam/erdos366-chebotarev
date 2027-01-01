import T68Global
import T68LocalTap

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

/-- Spectral 6856–6859. The target of reduction is the actual completed
local ring modulo the j-th power of any uniformizer. -/
theorem low_energy {a t : ℝ} (ht : a ≤ t)
    (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n) (hl : J+n-1 ≤ L) (hm : L < m)
    (hj : j ≤ J) (hb : IsBand b) (hi : SimpleBand ((p:ℝ)^(place G₀).f) b)
    (hu : ∀ᵐ z ∂logHaar, ∃ i : ℤ, ((p:ℝ)^(place G₀).f)^i*z ∈ b)
    (hf : Window 0 f) (hs : ∀ᵐ z ∂logHaar, z ∉ b → f z = 0)
    (hc : ∀ᵐ z ∂logHaar, z ∈ b → f z = t-a)
    (hd : ∀ᵐ z ∂logHaar, z ∈ b → z*f z ≤ Real.log p / (place G₀).e)
    (π : (place G₀).adicCompletionIntegers E)
    (hπ : Valued.v (algebraMap ((place G₀).adicCompletionIntegers E)
      ((place G₀).adicCompletion E) π) = WithZero.exp (-1 : ℤ)) :
    letI := finite_local G₀ π hπ j
    arithmetic Z I ι σ a j L m f =
      (Probe.tap (up t)).pull (up a)
        (fun _ => (localProject G₀ (in_range G₀ (show j ≤ L by omega)) π hπ).toAddMonoidHom) :=
  (global_tap Z I ι σ ht hκ hJ hn hl hm hj hb hi hu hf hs hc hd).trans
    (local_pull Z I G₀ _ π hπ a t)

end
end Erdos366.Tile
