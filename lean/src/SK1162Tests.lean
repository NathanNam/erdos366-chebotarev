import SK1161Verdict
import SK924End
import SK389Gap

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


open Finset WindowPrice Profile
open scoped BigOperators
set_option maxRecDepth 32000

/-- Spectral 3058–74. Taps can have different codomains. -/
structure Tap1162 {X : Type} (A : Env X) where
  Y : Type
  [fy : Fintype Y]
  [gy : AddCommGroup Y]
  c : Cut
  h : ℝ
  f : X → Y
  typed : A.Typed c.I f

attribute [local instance] Tap1162.fy Tap1162.gy

/-- A finite context. Relabelling the image of a body tap as a subset
of X is lossless. Each window is represented by numerator and denominator. -/
structure Test1162 (K : Type) [Field K] [NumberField K] where
  X : Type
  [fx : Fintype X]
  [nx : Nonempty X]
  rows : Rows X
  body : List (Plane × (X → X))
  sep : ∀ x y, (∀ t ∈ body, t.2 x = t.2 y) → x = y
  taps : List (Tap1162 (⟨rows.rel, rows, rfl⟩ : Env X))
  m : ℕ
  w : Fin m → Win K (⟨rows.rel, rows, rfl⟩ : Env X)
  band : Fin m → OAI.NumberTheory.Beal.Band
  h : Fin m → ℝ
  level : ℤ

attribute [local instance] Test1162.fx Test1162.nx

def env1162 (T : Test1162 E) : Env T.X := ⟨T.rows.rel, T.rows, rfl⟩

def directions1162 (D : Set ℝ) (I : Sector) : Prop := I.lo ∈ D ∧ I.hi ∈ D

def allowed1162 (D : Set ℝ) (T : Test1162 E) : Prop :=
  (∀ i, directions1162 D (T.rows.tag i)) ∧
  (∀ t ∈ T.taps, directions1162 D t.c.I ∧ directions1162 D t.c.J) ∧
  ∀ i, directions1162 D (T.w i).cut.I ∧ directions1162 D (T.w i).cut.J

def arg1162 (T : Test1162 E) (i : Fin T.m) (a : T.X) : E :=
  ((T.w i).x a : E) / ((T.w i).d : E)

/-- Spectral 3076–96. Translate the common low floor to zero. The
translation charge is identical on both sides of each price difference.
No averaging over changes of frequency units occurs here. -/
def value1162 {v : FinPlace E} {κ : ℝ} (L : ScaledModel v κ)
    (T : Test1162 E) (a : ℝ) (δ : Fin T.m → ℝ) : ℝ :=
  let body : Read L.series (fun _ => env1162 T) :=
    (T.body.map fun t => (Read.tap (t.1 - up a) (Y := fun _ => T.X)
      (fun _ => t.2) : Read L.series (fun _ => env1162 T))).toFinset.sup id
  let taps : Read L.series (fun _ => env1162 T) :=
    (T.taps.map fun t => ((Probe.mask (I := t.c.I) (X := fun _ => t.Y)
      t.c.J 0 (up (max 0 (t.h - a)))).read (fun _ => t.f) :
      Read L.series (fun _ => env1162 T))).toFinset.sup id
  let windows : Read L.series (fun _ => env1162 T) :=
    univ.sup fun i => (T.w i).read L (T.band i) (T.h i - a)
      ((T.w i).slope v κ + δ i)
  Asymptotic.st (body ⊔ taps ⊔ windows).cost

/-- Source lines 3139–55. A mode M window and a cascade leg
are both full and integral. Mode R alone carries a signed shift. -/
def full1162 (T : Test1162 E) (i : Fin T.m) : Prop :=
  (T.w i).cut.J = (T.w i).cut.I ∧ ∀ a, IsIntegral ℤ (arg1162 T i a)

def modeM1162 (T : Test1162 E) (i : Fin T.m) (φ : E →+* ℂ) : ℝ :=
  let l := (T.band i).lo
  let u := (T.band i).hi
  (T.w i).cut.I.mass * (1/l - 1/u) *
    (Real.log (Real.sqrt (1 + 𝔼 a, ‖φ (arg1162 T i a)‖ ^ 2)) + modePsi (u/l))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Tap1162
#print axioms Erdos366.Skeleton.Neutral.Test1162
#print axioms Erdos366.Skeleton.Neutral.env1162
#print axioms Erdos366.Skeleton.Neutral.directions1162
#print axioms Erdos366.Skeleton.Neutral.allowed1162
#print axioms Erdos366.Skeleton.Neutral.arg1162
#print axioms Erdos366.Skeleton.Neutral.value1162
#print axioms Erdos366.Skeleton.Neutral.full1162
#print axioms Erdos366.Skeleton.Neutral.modeM1162
