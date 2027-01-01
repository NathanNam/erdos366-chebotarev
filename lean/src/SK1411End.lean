import SK1410End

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


section
open Matrix Erdos366.Chain Finset
set_option maxHeartbeats 3300000
variable {F D X : Type} [Fintype F] [Fintype D] [Fintype X]
    [DecidableEq F] [DecidableEq D] (σ : F ≃ D)
    (l h p q : D → ℝ) (x : X → D → ℂ) (r : ℝ)

theorem reindex1411 (H : feasible918 (fun _ => ()) l h p q x r) :
    ∃ w : Link Unit F, w.l = h ∘ σ ∧
      (∀ i j, w.L i j ≠ 0 → l (σ j) ≤ l (σ i)) ∧
      (∀ i, 0 < (w.L i i).re ∧ (w.L i i).im = 0 ∧
        0 < (w.U i i).re ∧ (w.U i i).im = 0) ∧
      charge746 w (fun a => x a ∘ σ) + tax807 (p ∘ σ) (q ∘ σ) w ≤ r := by
  obtain ⟨b,_,he,hL,hU,hl,hc⟩ := H
  refine ⟨rename809 σ b,congrArg (fun z => z ∘ σ) he,fun i j => hl (σ i) (σ j),?_,?_⟩
  · intro i
    have zero (y : ℂ) (hy : (y.re : ℂ) = y) : y.im = 0 :=
      (congrArg Complex.im hy).symm
    exact ⟨(hL (σ i)).1,zero _ (hL (σ i)).2,(hU (σ i)).1,zero _ (hU (σ i)).2⟩
  · rw [sameCost809,sameTax809,add_comm]
    exact hc

end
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
local notation "edge" => edge912 I₀ (reciprocal1406 g) t

local notation "H₀" => page1406 T Q k g a ht
local notation "P₀" => sector1406 T Q k
local notation "B₀" => band1406 T Q k g ht

variable (v : InfinitePlace K)

variable (b : Fin Q.k)
local notation "I₁" => Fin (Block1162.m (Q.block b))
local notation "C₀" => I₁ × Shell901 D n

local notation "embed" => (@Sigma.mk (Fin (Modes1162.k Q)) (fun r => Fin (Block1162.m (Modes1162.block Q r))) b)
local notation "path" => promote1409 T Q (n:=n) b
local notation "lo" => (fun c : C₀ => edge (path c) k.val)
local notation "hi" => (fun c : C₀ => edge (path c) (k.val+1))
local notation "ω" => Sector.mass (Block1162.sector (Q.block b))
local notation "costL" => (fun c : C₀ => ω / lo c)
local notation "costR" => (fun c : C₀ => ω / hi c)
local notation "xs" => (fun (x : J → T.X) (c : C₀) => signals1408 T Q k g ht a v x (path c))

def order1411 := (Fintype.equivFin C₀).symm

def bound1411 (κ : ℝ) := added1410 T Q k g (t:=t) b +
    ∑ z : J, price510 T (Q.block b) κ v (φ v) / (κ * (ρ z).val)

theorem indexed1411 {κ : ℝ} (hk : 0 < κ)
    (h : Function.Injective (fun c : Column911 D n => edge c (k.val+1))) :
    let u := order1411 T Q (n:=n) b
    ∃ w : Erdos366.Chain.Link Unit (Fin (Fintype.card C₀)), w.l = hi ∘ u ∧
      (∀ i j, w.L i j ≠ 0 → lo (u j) ≤ lo (u i)) ∧
      (∀ i, 0 < (w.L i i).re ∧ (w.L i i).im = 0 ∧
        0 < (w.U i i).re ∧ (w.U i i).im = 0) ∧
      @charge746 Unit _ (J → T.X) _ _ (H₀).fx w (fun x => xs x ∘ u) +
      tax807 (costL ∘ u) (costR ∘ u) w ≤ bound1411 T Q k g (t:=t) v b κ := by
  let _ : Fintype (J → T.X) := (H₀).fx
  exact reindex1411 (order1411 T Q (n:=n) b) lo hi costL costR xs _
    (node1410 T Q k g ht a v b hk h)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reindex1411
#print axioms Erdos366.Skeleton.Neutral.order1411
#print axioms Erdos366.Skeleton.Neutral.bound1411
#print axioms Erdos366.Skeleton.Neutral.indexed1411
