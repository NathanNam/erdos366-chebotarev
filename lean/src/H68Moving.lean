import H68Rect
import H68JointTap

namespace Erdos366.Raise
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
open Erdos366.Frob Erdos366.Tile

variable (Z) (I : Sector) [IsGalois ℚ E]
variable (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
variable {x y a θ : ℝ} {S : Sector}
variable {D : Z.ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)] {A : ∀ i, Env (D i)}

/-- The fixed probe is taken at the larger of the actual endpoints,
separately for each reading. The ambient floor may be lower. -/
theorem moving (hS : S ≤ I) (c₀ : ℝ) (hθ : θ ∈ Icc 0 1)
    (hκ : 0 < κ) (hm : L < m) (hn : 1 ≤ n) (hL : 0 < L) (hl : j+n-1 ≤ L)
    (hb : IsBand b)
    (hx : Admissible b (top v.resPrime n L m) (rise 0 (x-a) b))
    (hy : Admissible b (top v.resPrime n L m) (rise 0 (y-a) b))
    {w : ∀ i, D i → ModO E (p^L)} (hw : ∀ᶠ i in Z.U, (A i).Typed I (w i)) :
    Joint θ (((arithmetic Z S ι σ a j L m (rise 0 (x-a) b)).focus I (up c₀)).read w :
      Read Z.series A)
      (((arithmetic Z S ι σ a j L m (rise 0 (y-a) b)).focus I (up c₀)).read w)
      (((arithmetic Z S ι σ a j L m (rise 0 (mix θ x y-a) b)).focus I (up c₀)).read w) := by
  have hT : Admissible b (top v.resPrime n L m) (rise 0 (max x y-a) b) := by
    rcases le_total x y with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have h (s : ℝ) (hs : s ≤ max x y) := move_top Z S ι σ hs hκ hm hn hL hl hb hT
  rw [h x (le_max_left ..),h y (le_max_right ..),
    h (mix θ x y) (mix_le hθ (le_max_left ..) (le_max_right ..))]
  exact focused hS hw _ a c₀ (max x y) x y θ hθ (le_max_left ..) (le_max_right ..)

theorem moving_same (hθ : θ ∈ Icc 0 1)
    (hκ : 0 < κ) (hm : L < m) (hn : 1 ≤ n) (hL : 0 < L) (hl : j+n-1 ≤ L)
    (hb : IsBand b)
    (hx : Admissible b (top v.resPrime n L m) (rise 0 (x-a) b))
    (hy : Admissible b (top v.resPrime n L m) (rise 0 (y-a) b))
    {w : ∀ i, D i → ModO E (p^L)} (hw : ∀ᶠ i in Z.U, (A i).Typed I (w i)) :
    Joint θ ((arithmetic Z I ι σ a j L m (rise 0 (x-a) b)).read w : Read Z.series A)
      ((arithmetic Z I ι σ a j L m (rise 0 (y-a) b)).read w)
      ((arithmetic Z I ι σ a j L m (rise 0 (mix θ x y-a) b)).read w) := by
  simpa only [Probe.focus_self] using
    moving Z I ι σ le_rfl a hθ hκ hm hn hL hl hb hx hy hw

end
end Erdos366.Raise
