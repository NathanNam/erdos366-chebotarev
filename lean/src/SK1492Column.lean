import SK1492Data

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


open scoped BigOperators
open Finset WindowPrice Profile Gauss ScaledModel Erdos366.Chain Erdos366.Register Erdos366.Noise
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 5400000
set_option maxRecDepth 32000
variable {K X : Type} [Field K] [NumberField K] {A : Env X}

structure Past1492 (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X) where
  w : Win K A
  B : Band
  h : ℝ
  full : w.cut.J = w.cut.I ∧ ∀ x, IsIntegral ℤ (arg1492 w x)

def Past1492.test (p : Past1492 K A) : Test K A := Test.win p.w p.B p.h

variable [Fintype X]

def ordinary1492 (w : Win K A) (B : Band) (φ : K →+* ℂ) :=
  let l := B.lo
  let u := B.hi
  w.cut.I.mass * (1/l - 1/u) *
    (Real.log (Real.sqrt (1 + 𝔼 a, ‖φ (arg1492 w a)‖ ^ 2)) + modePsi (u/l))

def Past1492.fee (p : Past1492 K A) (κ : ℝ) :=
  ∑ v : InfinitePlace K, (Place.inf v).weight * (κ * ordinary1492 p.w p.B v.embedding)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Past1492
#print axioms Erdos366.Skeleton.Neutral.Past1492
#print axioms Erdos366.Skeleton.Neutral.ordinary1492
#print axioms Erdos366.Skeleton.Neutral.Past1492
