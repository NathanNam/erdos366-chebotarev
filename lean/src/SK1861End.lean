import SK1860End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Filter Real NumberField OAI.NumberTheory.Transcendence.Arith
open Erdos366.RegisterGate Erdos366.Phases Erdos366.CommonCuts Erdos366.GroupOrder
open Erdos366.UniformStep (width pad grain Separate)
open Erdos366.RunFactors (Closing Singles Slot Frame)
open Erdos366.ShadowGate (marker)
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.SingleRuns
open Erdos366.QuotientTerm Erdos366.DigitPrice Erdos366.DigitLifts
open scoped NumberField
variable {k e : ℕ} (B : Board L E G k e)

open Erdos366.Paths
omit [IsGalois ℚ E]
variable (s : Signs G k)
  {δ : 𝓞 E} {tag : L → Sector} {I : Sector} {tree : Tree L Unit}
variable (F : Update1843 G δ tag I tree) (m : Factors1856 B)
  (start : Frame G δ Unit tag I tree) (a : Fin G)

open Erdos366.RunFactors (Layout Sized)
variable {C V : ℝ} {c : L → ℝ} {n u : ℕ} {P₀ : Supply1856 B}
  {t : Fin (lengthOf B) → ℝ}


theorem sizeWalk1861 (j : Picks G) (valid : ∀ w q, Safe1842 w q → Added1837 w q (F w q))
    (H : Conditions B t C V n tag tree c) (M : Rates1856 B P₀ t m)
    (init : Sized V start) (lim : Erdos366.Paths.heightAt V (G * stride B) ≤ C*(G:ℝ)^u)
    (r : ℕ) (hr : r ≤ count B (s a) + 1) :
    Sized (C*(G:ℝ)^u) (inside1857 B s F m (frames1857 B s F m start a.val) a r) := by
  have pre := frames_size1860 B s F m start j valid H M init a.val a.isLt.le
  have sz := interior_size1860 B s F m _ a j valid H M pre r hr
  have total : clock B s a.val + r ≤ G * stride B := calc
    _ ≤ clock B s (a.val+1) := by rw [time_next]; exact Nat.add_le_add_left hr _
    _ ≤ clock B s G := time_mono B s a.isLt
    _ ≤ _ := time_limit B s G
  apply Erdos366.RunFactors.enlarge_size sz
  apply le_trans _ lim
  exact mul_le_mul_of_nonneg_left (add_le_add_left (Nat.cast_le.mpr total) _)
    (by linarith only [H.v1])

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sizeWalk1861
