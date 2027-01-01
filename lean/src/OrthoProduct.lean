import OrthoPath

/-! The path formula is preserved from the empty history onward. -/
namespace Global366.SlotEnergy.Component.Splice.Ortho
open Matrix Chain Volume Interlace GainLink.Packet GainLink NumberField Filter SymStep
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {K Z : Type} [Field K] [NumberField K] {x y c d : K} {n J : ℕ}
  {p : Z → Spec} {cl : Z → Aut K} {v w : State Z n}
open Finset Net

theorem extend_paths (A : Net K Z n) (h : A.Corner) (hp : Paths A.X)
    (x y c d : K) (p : Z → Spec) (cl : Z → Aut K) (v : State Z n)
    (es : List (Event (Aut K))) :
    Paths (Net.extend p cl x y c d A v es).X := by
  induction es generalizing v A with
  | nil => exact hp
  | cons e es ih =>
    rw [Net.extend]
    apply ih
    · intro i j
      exact (corner_mul A.X (pick (e.Selected p cl n) (mono n x y c d e.who))
        (place (e.Selected p cl n) (mono n d (-y) (-c) x e.who)) e.up i j).trans (h i j)
    · exact paths_add A.X (pick (e.Selected p cl n) (mono n x y c d e.who))
        (place (e.Selected p cl n) (mono n d (-y) (-c) x e.who)) e.up h hp

theorem full_paths (x y c d : K) (p : Z → Spec) (cl : Z → Aut K)
    (n : ℕ) (es : List (Event (Aut K))) :
    Paths (Net.matrix n p cl x y c d es).X := by
  apply extend_paths
  · intro i j
    simp [beginNet,Matrix.one_apply]
  · intro s
    exact Empty.elim s

end
end Global366.SlotEnergy.Component.Splice.Ortho
open Global366.SlotEnergy.Component.Splice.Ortho
#print axioms full_paths
