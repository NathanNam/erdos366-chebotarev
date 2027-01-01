import SK608End
import SK582End
import SK584End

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
set_option maxHeartbeats 4500000

open Finset


variable (a : I)
local notation "A[" k "]" => sub521 P k
local notation "r₀" => Sensor.ratio (P.base (0,a))
local notation "D[" g "," n "]" => diagonal555 P (0,a) g n
variable (p : InfinitePlace K → Fin 2 → Equiv.Perm I)
local notation "L[" v "]" => shuffle565 P (turn580 (p v))
local notation "M[" v "," g "," n "]" => shuffle565 D[g,n] (turn580 (p v))


omit [NumberField K] [IsGalois ℚ K] [Fintype I] [Fintype X] [Nonempty X] in
theorem pulse610 (hwt : ∀ v i, P.weight (turn580 (p v) i) = P.weight i)
    (hr : ∀ i, Sensor.ratio (P.base i) = r₀)
    (hpw : ∀ k, ∃ c : ℝ, 0 < c ∧ ∀ i, P.weight (i,k) = c * P.weight (i,a))
    (g : Factor) (n : ℕ) (y : I → ℝ) (v : InfinitePlace K) (k : I) :
      (frame602 (sub521 M[v,g,n] k) (fun _ => y k)).2 =
        (frame602 (sub521 M[v,g,n] a) (fun _ => y a)).2 := by
  have he (j : I) :
      (frame602 (sub521 M[v,g,n] j) (fun _ => y j)).2 =
        (pick506 (sub521 D[g,n] j) (fun _ => 0) True).2 := by
    rw [same602]
    have ht := (scale582 (p v) True P a g n (hwt v) hr 0 0 j).1
    simpa only [pick506,ite_eq_left trivial] using ht
  obtain ⟨c,hc,hm⟩ := hpw k
  rw [he,he]
  exact pulse556 P a hr g n 0 True k hc hm

omit [NumberField K] [IsGalois ℚ K] [Fintype I] [Fintype X] [Nonempty X] in
theorem steps610 (hr : ∀ i, Sensor.ratio (P.base i) = r₀)
    (g : Factor) (n : ℕ) (y : I → ℝ) (hy : ∀ k, 1-r₀ ≤ 3*r₀*y k)
    (v : InfinitePlace K) (k : I) (j : Fin (n+1)) :
    let R := sub521 M[v,g,n] k
    4*spent484 R 0 j*spent484 R 1 j ≤
      3*(spent484 R 0 j+spent484 R 1 j)*gap602 R j*y k := by
  intro R
  refine step608 R ?_ (hy k) j
  intro i
  exact (ratio555 P (0,a) g n (turn580 (p v) (i,k))).trans (hr _)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pulse610
#print axioms Erdos366.Skeleton.Neutral.steps610
