import SK1415End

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



open Finset
theorem account1416 {R B : Type} [Fintype R] [Fintype B] {Z : R → Type} [∀ i, Fintype (Z i)]
    {κ : ℝ} (hk : 0 < κ) (y : ℝ) (p : B → ℝ) (s : ∀ i, Z i → ℝ)
    (d : R → B → ℝ) (e : B → ℝ) :
    κ * ((∑ i, ∑ z, y / s i z) +
      ∑ b, ((∑ i, (d i b + ∑ z, p b / (κ * s i z))) + e b)) =
    (∑ i, ∑ z, (κ * y + ∑ b, p b) / s i z) +
      κ * ((∑ i, ∑ b, d i b) + ∑ b, e b) := by
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun b i => d i b),
    sum_comm (f := fun b i => ∑ z, p b / (κ * s i z))]
  have h (i : R) :
      κ * (∑ z, y / s i z) + κ * (∑ b, ∑ z, p b / (κ * s i z)) =
      ∑ z, (κ * y + ∑ b, p b) / s i z := by
    rw [sum_comm (f := fun b z => p b / (κ * s i z)),mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [add_div,mul_div_assoc,← sum_div,div_mul_eq_div_div_swap,
      mul_div_cancel₀ _ hk.ne']
  rw [← sum_congr rfl (fun i _ => h i),sum_add_distrib,← mul_sum,← mul_sum]
  ring
open Finset WindowPrice Profile Gauss ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 9600000
set_option maxRecDepth 78000
variable {K : Type} [Field K] [NumberField K] {φ : InfinitePlace K → (K →+* ℂ)}
    (T : Test1162 K) (Q : Modes1162 T φ)
    (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)

open Sensor
variable {n : ℕ} (k : Fin (n+1))
local notation "D" => labels1392 T Q
local notation "J" => Shell901 D k.val
local notation "Y" => Missing917 D k
local notation "I₀" => interval1392 T Q

variable (g : Factor) {t : ℝ} (ht : 0 < t) (a : ℝ)
local notation "ix" => lookup1405 T Q k
local notation "ρ" => factor1165 I₀ g (k:=Fin.val k)
local notation "ε₀" => edge912 I₀ (reciprocal1406 g) t

local notation "H₀" => page1406 T Q k g a ht
local notation "P₀" => sector1406 T Q k
local notation "B₀" => band1406 T Q k g ht

variable (v : InfinitePlace K)

variable (b : Fin Q.k)
local notation "I₁" => Fin (Block1162.m (Q.block b))
local notation "C₀" => I₁ × Shell901 D n

local notation "embed" => (@Sigma.mk (Fin (Modes1162.k Q)) (fun r => Fin (Block1162.m (Modes1162.block Q r))) b)
local notation "path" => promote1409 T Q (n:=n) b
local notation "lo" => (fun c : C₀ => ε₀ (path c) k.val)
local notation "hi" => (fun c : C₀ => ε₀ (path c) (k.val+1))
local notation "ω" => Sector.mass (Block1162.sector (Q.block b))
local notation "costL" => (fun c : C₀ => ω / lo c)
local notation "costR" => (fun c : C₀ => ω / hi c)
local notation "xs" => (fun (x : J → T.X) (c : C₀) => signals1408 T Q k g ht a v x (path c))

local notation "ord" => order1411 T Q (n:=n) b
local notation "cols" => Fin (Fintype.card C₀)
local notation "at₀" => strip1412 T Q (n:=n) b
local notation "pages" => (fun r : Fin (n+1) => page1406 T Q r g a ht)
variable {κ : ℝ} (hk : 0 < κ)
  (hi₀ : apart1414 T Q (n:=n) g t)


local notation "A₀" => partition1414 T Q g ht a hk hi₀
local notation "C₁" => Partition1162.c (A₀)

theorem cost1416 :
    arch510 T Q κ v =
    κ * (∑ i, ungrouped1403 T (φ v) (used1403 T Q) Q.r i) +
      ∑ j, price510 T (Q.block j) κ v (φ v) := by
  unfold arch510
  rw [mul_sum]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  unfold ungrouped1403 used1403
  split
  · rw [mul_zero]
  · cases Q.r i <;> rfl

def extra1416 :=
  (∑ r : Fin (n+1), ∑ j, added1410 T Q r g (t:=t) j) +
    ∑ j, final1415 T Q (n:=n) g (t:=t) j

theorem arch1416 :
    κ * arch1162 pages A₀ v ≤
    (∑ r : Fin (n+1), ∑ z : Shell901 D r.val,
      arch510 T Q κ v / (factor1165 I₀ g z).val) +
    κ * extra1416 T Q (n:=n) g (t:=t) := by
  rw [cost1416, extra1416, ← account1416 hk]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hk.le
  · refine le_of_eq (Finset.sum_congr rfl fun r _ => ?_)
    refine Eq.trans ?_ (ordinary1415 T Q r g ht a v hk hi₀)
    refine Finset.sum_congr rfl fun i _ => ?_
    refine if_congr Iff.rfl rfl ?_
    cases (A₀).r r i <;> rfl
  · exact Finset.sum_le_sum fun j _ => node1415 T Q g ht a v j hk hi₀


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.account1416
#print axioms Erdos366.Skeleton.Neutral.cost1416
#print axioms Erdos366.Skeleton.Neutral.extra1416
#print axioms Erdos366.Skeleton.Neutral.arch1416
