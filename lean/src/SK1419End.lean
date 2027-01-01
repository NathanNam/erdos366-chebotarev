import SK1418End
import SK919End
import SK906End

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

local notation "mass₀" => (fun i : D => Sector.mass (Block1162.sector (Modes1162.block Q (Sigma.fst i))))

theorem sumPad1419 :
    (∑ r : Fin (n+1), ∑ j, added1410 T Q r g (t:=t) j) =
      extras914 I₀ (reciprocal1406 g) n mass₀ t := by
  rw [← fees919]
  refine sum_congr rfl fun r _ => ?_
  rw [subtotal919, ← Equiv.sum_comp (whole1404 r (fun j : Fin Q.k => Fin (Q.block j).m)),
    Fintype.sum_sigma]
  rfl

def terminal1419 := (1 - Real.eulerMascheroniConstant)/2 *
  ∑ i : D, (Q.block i.1).sector.mass / (I₀ i).hi

theorem fee1419 :
    g.val * (∑ r, final1415 T Q (n:=n) g (t:=t) r) =
      terminal1419 T Q * shellMass901 I₀ n := by
  have hs := (all1412 T Q (n:=n)).sum_comp (fun c => mass₀ c.1 / ε₀ c (n+1))
  rw [Fintype.sum_sigma] at hs
  have hf : (∑ c : Column911 D n, mass₀ c.1 / ε₀ c (n+1)) =
      g.val⁻¹ * ((∑ i, mass₀ i / (I₀ i).hi) * shellMass901 I₀ n) := by
    rw [Fintype.sum_prod_type]
    simp only [edge912,Nat.not_succ_le_self,ite_false]
    exact last906 n I₀ (reciprocal1406 g) mass₀
  unfold final1415 terminal1419
  rw [← mul_sum, mul_left_comm g.val, mul_assoc ((1 - Real.eulerMascheroniConstant)/2)]
  exact congrArg (fun y => (1-Real.eulerMascheroniConstant)/2 * y)
    ((congrArg (fun y => g.val * y) (hs.trans hf)).trans (mul_inv_cancel_left₀ g.property.ne' _))

theorem limit1419 (n : ℕ) :
    Tendsto (fun x : ℝ => g.val * extra1416 T Q (n:=n) g (t:=x))
      (𝓝[>] 0) (𝓝 (terminal1419 T Q * shellMass901 I₀ n)) := by
  simp only [extra1416,sumPad1419,mul_add,fee1419]
  simpa only [mul_zero,zero_add] using
    ((total914 I₀ (reciprocal1406 g) n mass₀).const_mul g.val).add_const
      (terminal1419 T Q * shellMass901 I₀ n)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sumPad1419
#print axioms Erdos366.Skeleton.Neutral.terminal1419
#print axioms Erdos366.Skeleton.Neutral.fee1419
#print axioms Erdos366.Skeleton.Neutral.limit1419
