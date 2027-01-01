import T68Low
import T68UpperEss
import OAI.NumberTheory.Beal.JetBounds.Descent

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

variable (Z) (I : Sector) [IsGalois ℚ E] (G : Fontaine.Branch v.resPrime E) {t : ℝ}

/-- At low energy, descent works without either fullness or simplicity. -/
theorem descent (hκ : 0 < κ) (hm : L < m) (hL : 0 < L) (hj : j ≤ (place G).e * L)
    (hf : Window 0 f) (hd : ∀ᵐ z ∂logHaar, z*f z ≤ Real.log p / (place G).e)
    (ht : 0 ≤ t) (hu : ∀ᵐ z ∂logHaar, f z ≤ t) :
    ∃ F : Probe Z.series I (fun _ => Alphabet G j),
      Probe.tap 0 ≤ F ∧ F ≤ Probe.tap (up t) ∧
      F.pull 0 (fun _ => (project G hj).toAddMonoidHom) =
        baseJet Z I L m (monomial v.resPrime G j) f := by
  have h := literal_upper Z I 0 L m (monomial v.resPrime G j) hκ hf ht hu
  rw [base_shift,up_zero,Probe.shift_zero,zero_add] at h
  exact Probe.exists_descend _ (base_floor Z I _ _ _ _) h (by simp [ht])
    (kernel_read Z I G hκ hm hL hj hf hd)

end
end Erdos366.Tile
