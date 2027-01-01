import SK1414End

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

def final1415 :=
  (1 - Real.eulerMascheroniConstant)/2 *
    ∑ i : cols, ω / ε₀ (at₀ i) (n+1)

theorem node1415 :
    nodeTotal1162 pages (C₁ b) v (φ v) ≤
      (∑ r : Fin (n+1), bound1411 T Q r g (t:=t) v b κ) + final1415 T Q (n:=n) g (t:=t) b := by
  unfold nodeTotal1162
  refine add_le_add (Finset.sum_le_sum ?_) le_rfl
  intro r _
  exact (indexed1411 T Q r g ht a v b hk (hi₀ r.succ)).choose_spec.2.2.2

theorem ordinary1415 :
    (∑ i, if (⟨k,i⟩ : Σ u : Fin (n+1), Fin (page1406 T Q u g a ht).m) ∈ covered1414 A₀
      then (0 : ℝ) else
      match (A₀).r k i with
      | none => modeM1162 H₀ i (φ v)
      | some _ => ((H₀).w i).cut.I.mass * Real.log 5 / ((H₀).band i).lo) =
    ∑ z : J, (∑ i, ungrouped1403 T (φ v) (used1403 T Q) Q.r i) / (ρ z).val := by
  refine Eq.trans ?_ (combine1403 T Q ix ρ k.val a P₀ B₀ (φ v))
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold ungrouped1403
  exact if_congr (used1414 T Q k g ht a hk hi₀ i) rfl rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.final1415
#print axioms Erdos366.Skeleton.Neutral.node1415
#print axioms Erdos366.Skeleton.Neutral.ordinary1415
