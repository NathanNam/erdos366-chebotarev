import SK1420End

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
set_option maxHeartbeats 1100000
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
variable (V : Finset (FinPlace K))

variable (M : Mean Factor) (hm : ∀ f : Factor → ℝ, Mean.Bdd f →
    ∀ u : Factor, M (fun y => f (y*u)) = M f)
local notation "gap₀" => defect1418 T Q D₀ Z₀ v₀ a hk V []

theorem scaled1421 (f : Factor → ℝ) :
    g.val * layer1417 T Q k g f =
    ∑ i : J, (scale901 I₀ i.val).val *
      f (g * reciprocal1406 (scale901 I₀ i.val)) := by
  rw [layer1417,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : ρ i = g * reciprocal1406 (scale901 I₀ i.val) :=
    Subtype.ext (div_eq_mul_inv _ _)
  rw [← h]
  have hu : (ρ i).val = g.val / (scale901 I₀ i.val).val := rfl
  have hg := g.property
  have hi₁ := (scale901 I₀ i.val).property
  rw [hu]
  field_simp

theorem bdd1421 (f : Factor → ℝ) (hf : Mean.Bdd f) :
    Mean.Bdd (fun (u : Factor) => u.val * layer1417 T Q k u f) := by
  simp only [scaled1421]
  refine Mean.Bdd.sum univ (fun (i : J) (u : Factor) => (scale901 I₀ i.val).val *
    f (u * reciprocal1406 (scale901 I₀ i.val))) (fun i _ => ?_)
  obtain ⟨R,hR⟩ := hf
  exact Mean.Bdd.smul (show Mean.Bdd (fun (u : Factor) => f (u * reciprocal1406 (scale901 I₀ i.val)))
    from ⟨R,fun u => hR _⟩) (scale901 I₀ i.val).val

include hm in
theorem shell1421 (f : Factor → ℝ) (hf : Mean.Bdd f) :
    M (fun (u : Factor) => u.val * layer1417 T Q k u f) = shellMass901 I₀ k.val * M f := by
  simp only [scaled1421,Mean.sum,Mean.mul,hm f hf,shellMass901,sum_mul]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scaled1421
#print axioms Erdos366.Skeleton.Neutral.bdd1421
#print axioms Erdos366.Skeleton.Neutral.shell1421
