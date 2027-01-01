import SK1301End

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (U : ∀ i, Win K (signal1256 Q i))
    (b : ℕ) (w : P₀ → F) (e : K →+* F)
open Gauss PowerPrice Erdos366.Noise
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators


variable (S c off : ℝ)
open Erdos366.Chain Erdos366.Head Erdos366.Sim

open Degree
attribute [local instance] Roots1292.field Roots1292.nf Roots1292.gal Degree.penaltyTheory
set_option maxHeartbeats 4700000
variable {m : ℕ} (G : ∀ j, Roots1292 K P₀ m j)
  (Y : ∀ j, Rig (G j).F (bundle1279 Q pp P₀ U j) (coords1262 Q))
  (he : ∀ j, (Y j).env = env1276 Q pp U (letters996 P₀ j))
  (hc : ∀ j, (Y j).coeff = array1279 Q pp P₀ U j (G j).w (G j).ι)

variable [Nonempty P₀] (hne : Nonempty (Ordinary1178 Q) ∨ Nonempty (Fin Q.k))
    (α β δ ρ : ℝ)
variable (sys : Gauss.System (algebraMap K (AlgebraicClosure K))) (j : ℕ) (hj : 0 < j)
local notation "T₀" => trial1297 Q pp P₀ U S off G Y hne β j hj
local notation "y₁" => base1297 Q pp P₀ U S α δ ρ j
local notation "y₀" => clean1298 Q pp P₀ U j S α δ

theorem ordered1302 (hρ : 0 ≤ ρ) (p : PriceAt sys.B) (hp : sys.arena.Generic p) :
    (T₀).price sys.arena p y₁ ≤ (T₀).price sys.arena p y₀ := by
  dsimp only [trial1297,sumTrial1296]
  rw [joint1160,cut1173]
  exact drop1301 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp (modes1297 Q) (mass1297 Q U) (α+1/2) hρ

theorem loss1302 (hv : Gauss.Core sys) (hρ : 0 ≤ ρ) :
    let J₀ := (T₀).price sys.arena
    let c₀ := J₀ sys.cold y₀
    let c₁ := J₀ sys.cold y₁
    0 ≤ c₀ - c₁ ∧ ∀ V : Finset (FinPlace K), ∀ t : ℝ,
      (∑ v ∈ V, v.place.weight * (c₀ - sys.mean v t (fun z => J₀ (sys.lab z) y₀))) ≤
      (∑ v ∈ V, v.place.weight * (c₁ - sys.mean v t (fun z => J₀ (sys.lab z) y₁))) +
        (∑ v ∈ V, v.place.weight) * (c₀ - c₁) := by
  intro J₀ c₀ c₁
  have h := ordered1302 Q pp P₀ U S off G Y hne α β δ ρ sys j hj hρ
  refine ⟨sub_nonneg.mpr (h _ sys.generic_cold),?_⟩
  intro V t
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have hle := (sys.mean v t).mono (hv.bounded_price (T₀) v t y₁)
    (hv.bounded_price (T₀) v t y₀) (fun z => h _ (sys.generic_lab z))
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.place.weight_pos.le
  change sys.mean v t (fun z => J₀ (sys.lab z) y₁) ≤
    sys.mean v t (fun z => J₀ (sys.lab z) y₀) at hle
  linarith only [hle]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ordered1302
#print axioms Erdos366.Skeleton.Neutral.loss1302
