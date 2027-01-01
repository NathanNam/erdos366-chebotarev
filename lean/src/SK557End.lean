import SK555End
import SK521End
import SK510End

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


open Gauss PowerPrice OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators
attribute [local instance] Cone.costs
variable {K X I : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X}
  [Fintype I] [Fintype X] [Nonempty X]
  (P : WindowPrice.Mux K A Unit (Fin 2 × I) 1) (d : PairData181)
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "S₀" => system196 d ι₀ (embedding196 K)
open scoped ComplexConjugate
open WindowPrice

open Erdos366.PacketCosts WindowPrice.Pool Mean
set_option maxHeartbeats 1600000

open Finset


variable (a : I)
local notation "A[" k "]" => sub521 P k
local notation "r₀" => Sensor.ratio (P.base (0,a))
local notation "D[" g "," n "]" => diagonal555 P (0,a) g n

omit [NumberField K] [IsGalois ℚ K] [Fintype X] [Nonempty X] [Fintype I] in
theorem leaf557 (hr : ∀ i, Sensor.ratio (P.base i) = r₀)
    (g : Factor) (n : ℕ) (y α : ℝ) (b : Prop) (k : I) :
    chain507 (sub521 D[g,n] k) (fun _ => y) b α = g.val *
      ((∑ j : Fin (n+1), r₀^j.val) * goal509 b (P.weight (0,k)) (P.weight (1,k)) r₀ y +
      terminal259 (P.weight (0,k)*r₀^(n+1)) (P.weight (1,k)*r₀^(n+1)) +
      (P.weight (0,k)+P.weight (1,k))*Real.exp (-2*α)/2) := by
  have h (i) : Sensor.ratio ((sub521 D[g,n] k).base i) = r₀ :=
    (ratio555 P (0,a) g n (i,k)).trans (hr (i,k))
  have w (i) : (sub521 D[g,n] k).weight i = P.weight (i,k)*g.val :=
    price555 P (0,a) g n (i,k)
  rw [sum509 _ b ((h 1).trans (h 0).symm),h,w,w,scale509 b (P.weight_pos _)
    (P.weight_pos _) g.property (Sensor.ratio_pos _) (Sensor.ratio_lt _)]
  unfold terminal259
  ring

def side557 (i : Fin 2) := ∑ k, P.weight (i,k)
def total557 (b : Prop) (y : ℝ) :=
  ∑ k, goal509 b (P.weight (0,k)) (P.weight (1,k)) r₀ y

omit [NumberField K] [IsGalois ℚ K] [Fintype X] [Nonempty X] in
theorem sum557 (hr : ∀ i, Sensor.ratio (P.base i) = r₀)
    (g : Factor) (n : ℕ) (y α : ℝ) (b : Prop) :
    (∑ k, chain507 (sub521 D[g,n] k) (fun _ => y) b α) = g.val *
      ((∑ j : Fin (n+1), r₀^j.val) * total557 P a b y +
        terminal259 (side557 P 0*r₀^(n+1)) (side557 P 1*r₀^(n+1)) +
        (side557 P 0 + side557 P 1)*Real.exp (-2*α)/2) := by
  simp only [leaf557 P a hr,← Finset.mul_sum,Finset.sum_add_distrib,terminal259,
    ← Finset.sum_div,← Finset.sum_mul,total557,side557]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.leaf557
#print axioms Erdos366.Skeleton.Neutral.side557
#print axioms Erdos366.Skeleton.Neutral.total557
#print axioms Erdos366.Skeleton.Neutral.sum557
