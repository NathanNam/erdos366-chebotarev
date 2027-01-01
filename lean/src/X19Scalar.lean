import W19Source

namespace Erdos366.Diagonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {s : Set ℝ} {l d : ℕ}
    (B : Frame Z (l+1) d s) (I : Sector) {x : Tilt v.resPrime}

theorem bracket_kernel
    (he : nu v.resPrime x ∈ Icc 0 (ceiling v.resPrime (l+1) d))
    (t : Tilt v.resPrime) (ht : t ≠ 0) (hle : nu v.resPrime t ≤ nu v.resPrime x) :
    (chooseRep (ordinary Z (l+1) d)).ker (L62.bracket v.resPrime t) (block B I he) =
      block B I (show nu v.resPrime t ∈ Icc 0 (ceiling v.resPrime (l+1) d) from
        ⟨height_nonneg _ _, hle.trans he.2⟩) := by
  rw [← lower_column B I he ht hle]
  apply le_antisymm
  · rw [le_kernel,← star_of_eq _ _ (on_bracket Z (l+1) d t)]
    exact ⟨Coeff.ker_le _ _ _, (Coeff.kill_ker _ _ _).le⟩
  · rw [Coeff.le_ker,star_of_eq _ _ (on_bracket Z (l+1) d t)]
    exact ⟨((le_kernel ..).mp le_rfl).1,le_bot_iff.mp ((le_kernel ..).mp le_rfl).2⟩

end
end Erdos366.Diagonal
