import H68Floor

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

theorem lower_rectangle {x a T₀ : ℝ} (b : Set ℝ) (hx : x ≤ T₀) :
    lowered (a-(a+(x-T₀))) (rise 0 (T₀-a) b) = rise 0 (x-a) b := by
  funext z
  by_cases hz : z ∈ b
  · simp only [lowered,rise,ite_eq_left hz]
    rcases le_total 0 (T₀-a) with h|h
    · rw [max_eq_right h,show T₀-a-(a-(a+(x-T₀))) = x-a by ring]
    · rw [max_eq_left h,max_eq_left (by linarith : 0-(a-(a+(x-T₀))) ≤ 0),
        max_eq_left (by linarith : x-a ≤ 0)]
  · simp only [lowered,rise,ite_eq_right hz,max_eq_left (by linarith : 0-(a-(a+(x-T₀))) ≤ 0)]

variable (Z) (I : Sector) [IsGalois ℚ E] (ι : E →+* ℂ_[v.resPrime]) (σ : E ≃ₐ[ℚ] E)
variable {x y a T₀ θ : ℝ}

/-- Spectral 7034–7041. One probe at the larger endpoint generates
the whole segment, restoring the supplied floor after each shift. -/
theorem move_top (hx : x ≤ T₀) (hκ : 0 < κ) (hm : L < m) (hn : 1 ≤ n) (hL : 0 < L) (hl : j+n-1 ≤ L)
    (hb : IsBand b)
    (hT : Admissible b (top v.resPrime n L m) (rise 0 (T₀-a) b)) :
    arithmetic Z I ι σ a j L m (rise 0 (x-a) b) =
      (arithmetic Z I ι σ a j L m (rise 0 (T₀-a) b)).shift (up (x-T₀)) ⊔ Probe.tap (up a) := by
  rw [← Rho.translated,raise_floor Z I ι σ (show a+(x-T₀) ≤ a by linarith) hκ hm hn hL hl hb hT,
    lower_rectangle b hx]

end
end Erdos366.Raise
