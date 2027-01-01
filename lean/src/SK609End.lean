import SK557End
import SK556End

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


omit [IsGalois ℚ K] [Nonempty X] in
theorem moments609 (hr : ∀ i, Sensor.ratio (P.base i) = r₀)
    (g : Factor) (n : ℕ) (y : I → ℝ)
    (hcap : ∀ i, ∑ k, P.weight (i,k) * (moment508 A[k] i / (y k)^2) ≤
      ∑ k, P.weight (i,k)) (i : Fin 2) (j : Fin (n+1)) :
    ∑ k, spent484 (sub521 D[g,n] k) i j * (moment508 (sub521 D[g,n] k) i / (y k)^2) ≤
      ∑ k, spent484 (sub521 D[g,n] k) i j := by
  have he (k : I) : moment508 (sub521 D[g,n] k) i = moment508 A[k] i := rfl
  have hpos : 0 < g.val * (r₀^j.val - r₀^j.succ.val) := by
    rw [Fin.val_succ,pow_succ]
    exact mul_pos g.property (sub_pos.mpr (mul_lt_of_lt_one_right
      (pow_pos (Sensor.ratio_pos _) _) (Sensor.ratio_lt _)))
  simp only [he,spent556 P a hr,mul_assoc,← Finset.mul_sum]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hcap i) hpos.le


def total609 (y : I → ℝ) :=
  ∑ k, goal509 True (P.weight (0,k)) (P.weight (1,k)) r₀ (y k)

omit [NumberField K] [IsGalois ℚ K] [Fintype X] [Nonempty X] in
theorem sum609 (hr : ∀ i, Sensor.ratio (P.base i) = r₀)
    (g : Factor) (n : ℕ) (y : I → ℝ) (α : ℝ) :
    (∑ k, chain507 (sub521 D[g,n] k) (fun _ => y k) True α) = g.val *
      ((∑ j : Fin (n+1), r₀^j.val) * total609 P a y +
        terminal259 (side557 P 0*r₀^(n+1)) (side557 P 1*r₀^(n+1)) +
        (side557 P 0 + side557 P 1)*Real.exp (-2*α)/2) := by
  simp only [leaf557 P a hr,← Finset.mul_sum,Finset.sum_add_distrib,terminal259,
    ← Finset.sum_div,← Finset.sum_mul,total609,side557]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.moments609
#print axioms Erdos366.Skeleton.Neutral.total609
#print axioms Erdos366.Skeleton.Neutral.sum609
