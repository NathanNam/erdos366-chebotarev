import W68Source
import F68Source

namespace Erdos366.First
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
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
open Erdos366.Frob Erdos366.Tile
open Erdos366.Raise
open scoped Topology
variable {D : Type} [Finite D] [Nonempty D]

variable [IsGalois ℚ E] (Z) (I : Sector) (ι : E →+* ℂ_[v.resPrime])
    (σ : E ≃ₐ[ℚ] E) (a : ℝ)
variable (φ : ∀ i, ModO E (v.resPrime.val^L) →+ Out Z L i)

/-- Spectral 6852–6854, on the ordinary lift itself. -/
theorem unramified (g₀ : E ≃ₐ[ℚ] E) (w : PPlace E v.resPrime)
    (hι : PPlace.ofHom v.resPrime ι = w)
    (hσ : IsArithFrobAt ℤ σ w.val.asIdeal) (h₁ : w.val.e = 1)
    (hφ : Label Z (branchOf (v := v) ι (σ * g₀)) L φ)
    (hκ : 0 < κ) (hj : 1 ≤ j) (hn : 1 ≤ n) (hl : j+n-1 ≤ L) (hm : L < m)
    (hb : IsBand b) (hf : Admissible b (top v.resPrime n L m) f)
    (hd : ∀ᵐ z ∂logHaar, z ∈ b → z * f z ≤ (j:ℝ)*Real.log p)
    (Ω : World Z.series) (x : Ω.Val (fun _ => ModO E (p^L)))
    (ht : Ω.Has (Probe.tap (up a) : Probe Z.series I _) x) (y : Ω.Val Z.R)
    (hy : Ω.Has (Probe.tap (up a) : Probe Z.series I _) y)
    (he : ∀ᶠ i in Z.U, ∀ ω, Red.mk (p^L) (y i ω) = φ i (x i ω))
    (hx : Ω.Has (arithmetic Z I ι g₀ a j L m (fun z => f ((p:ℝ)*z))) x) :
    Ω.Has (Z.win I .id a (fun r => a + f (r/κ))) y := by
  apply (first_layer Z I ι (σ * g₀) a φ hφ hκ hn (by omega) hm hb hf Ω x ht y hy he).mp
  exact hx.mono (Erdos366.Frob.ordinary Z I ι σ g₀ w hι hσ h₁ a hκ hj hn hl hm hf.1
    (global_bound (top_nonneg ..) hf.2.1 hf.2.2)
    (global_bound (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (prime_gt _)).le) hf.2.1 hd))

end
end Erdos366.First
