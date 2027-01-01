import SK1856End
import DE12Frames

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


def inside1857 : ℕ → Frame G δ Unit tag I tree
  | 0 => start
  | n+1 => if h : n < count B (s a)+1 then
      F (m a (s a) ⟨n,h⟩) (inside1857 n) else inside1857 n

theorem update_at1857 (d : Steps B (s a)) :
    inside1857 B s F m start a (d.val+1) =
      F (m a (s a) d) (inside1857 B s F m start a d.val) := by
  rw [inside1857,dite_eq_left d.isLt]

def frames1857 : ℕ → Frame G δ Unit tag I tree
  | 0 => start
  | n+1 => if h : n < G then
      inside1857 B s F m (frames1857 n) ⟨n,h⟩ (count B (s ⟨n,h⟩)+1) else frames1857 n

theorem boundary1857 :
    frames1857 B s F m start (a.val+1) =
      inside1857 B s F m (frames1857 B s F m start a.val) a (count B (s a)+1) := by
  rw [frames1857,dite_eq_left a.isLt]

theorem prefix_frames1857 (s' : Signs G k) (n : ℕ)
    (same : ∀ i : Fin G, i.val < n → s i = s' i) :
    frames1857 B s F m start n = frames1857 B s' F m start n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [frames1857,ih (fun i hi => same i (by omega))]
    split
    · next h =>
      let z : Fin G := ⟨n,h⟩
      have eq := same z (Nat.lt_succ_self n)
      have it (q : Frame G δ Unit tag I tree) (r : ℕ) :
          inside1857 B s F m q z r = inside1857 B s' F m q z r := by
        induction r with
        | zero => rfl
        | succ r step =>
          simp only [inside1857,step]
          rw [eq]
      rw [it,eq]
    · rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.inside1857
#print axioms Erdos366.Skeleton.Neutral.update_at1857
#print axioms Erdos366.Skeleton.Neutral.frames1857
#print axioms Erdos366.Skeleton.Neutral.boundary1857
#print axioms Erdos366.Skeleton.Neutral.prefix_frames1857
