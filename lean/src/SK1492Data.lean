import SK1491End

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

def arg1492 (w : Win K A) (x : X) := (w.x x : K) / (w.d : K)

structure Pack1492 (K : Type) [Field K] [NumberField K] {X : Type} [Fintype X] [Nonempty X]
    (A : Env X) where
  n : ℕ
  pos : 0 < n
  d : ℕ
  hd : 0 < d
  g : Fin n → Gal(K/ℚ)
  B : Fin n → Band
  disjoint : ∀ i j, i ≠ j → g i = g j → (B i).hi ≤ (B j).lo ∨ (B j).hi ≤ (B i).lo
  w : Fin d → Fin n → Win K A
  h : Fin d → Fin n → ℝ
  sector : Fin d → Sector
  mass : ℝ
  same : ∀ a, (sector a).mass = mass
  f : Fin d → X → K
  full : ∀ a i, ((w a i).cut.J = (w a i).cut.I ∧ ∀ x, IsIntegral ℤ (arg1492 (w a i) x)) ∧
    (w a i).cut.I = sector a
  conjugate : ∀ a i x, arg1492 (w a i) x = g i (f a x)
  Y : ℝ
  nonneg : 0 ≤ Y
  bound : (𝔼 a, variance1470 (f a)) ≤ Y^2

variable [Fintype X] [Nonempty X]
def Pack1492.test (p : Pack1492 K A) : Test K A :=
  ∑ ai : Fin p.d × Fin p.n, Test.win (p.w ai.1 ai.2) (p.B ai.2) (p.h ai.1 ai.2)

def Pack1492.fee [IsGalois ℚ K] (p : Pack1492 K A) (κ : ℝ) :=
  p.mass * p.d * (arch1473 p.g p.B κ + mass843 p.B κ / 2 * explicit1486 p.n p.Y)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.arg1492
#print axioms Erdos366.Skeleton.Neutral.Pack1492
#print axioms Erdos366.Skeleton.Neutral.Pack1492
#print axioms Erdos366.Skeleton.Neutral.Pack1492
