import SK1413End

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

local notation "pages" => (fun r : Fin (n+1) => page1406 T Q r g a ht)
def partition1414 {κ : ℝ} (hk : 0 < κ)
    (hi₀ : ∀ r : Fin (n+2), Function.Injective (fun c : Column911 D n => ε₀ c r.val)) : Partition1162 pages φ where
  k := Q.k
  c := fun i => chain1413 T Q g ht a i hk hi₀
  r := fun r => mode1402 T Q (lookup1405 T Q r)
  legal := fun r => legal1402 T Q (lookup1405 T Q r)
    (factor1165 I₀ g) r.val a (sector1406 T Q r) (band1406 T Q r g ht)
  unchanged := fun r k i => none1405 T Q k (strip1412 T Q r i)
  disjoint := by
    rintro ⟨r,k,i⟩ ⟨s,l,j⟩ h
    change (⟨k,cell1405 T Q k (strip1412 T Q r i)⟩ :
      Σ u : Fin (n+1), Fin (page1406 T Q u g a ht).m) =
      ⟨l,cell1405 T Q l (strip1412 T Q s j)⟩ at h
    have he : (k : Fin (n+1)) = l := (Sigma.mk.inj h).1
    subst l
    have hc := injective1405 T Q k (eq_of_heq (Sigma.mk.inj h).2)
    have hd := (all1412 T Q (n:=n)).injective
      (a₁:=⟨r,i⟩) (a₂:=⟨s,j⟩) hc
    cases (Sigma.mk.inj hd).1
    cases eq_of_heq (Sigma.mk.inj hd).2
    rfl

def apart1414 (t' : ℝ) := ∀ r : Fin (n+2),
  Function.Injective (fun c : Column911 D n => edge912 I₀ (reciprocal1406 g) t' c r.val)
variable {κ : ℝ} (hk : 0 < κ) (hi₀ : apart1414 T Q (n:=n) g t)


local notation "A₀" => partition1414 T Q g ht a hk hi₀
local notation "C₁" => Partition1162.c (A₀)

def covered1414 {t₀ : ℕ} {S₀ : Fin t₀ → Test1162 K} (P : Partition1162 S₀ φ) :=
  Set.range (fun z : Σ r : Fin P.k, Fin (P.c r).n × Fin (P.c r).m =>
    (⟨(P.c z.1).page z.2.1, (P.c z.1).col z.2.1 z.2.2⟩ : Σ u, Fin (S₀ u).m))
theorem used1414 (i : Fin (H₀).m) :
    (⟨k,i⟩ : Σ u : Fin (n+1), Fin (page1406 T Q u g a ht).m) ∈ covered1414 A₀ ↔
    i ∈ lifted1403 T Q ix := by
  rw [← image1405 T Q k]
  constructor
  · rintro ⟨⟨r,j,m⟩,h⟩
    change (⟨j,cell1405 T Q j (strip1412 T Q r m)⟩ :
      Σ u : Fin (n+1), Fin (page1406 T Q u g a ht).m) = ⟨k,i⟩ at h
    have he : (j : Fin (n+1)) = k := (Sigma.mk.inj h).1
    subst k
    exact ⟨strip1412 T Q r m,eq_of_heq (Sigma.mk.inj h).2⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨⟨r,j⟩,rfl⟩ := (all1412 T Q (n:=n)).surjective c
    exact ⟨⟨r,k,j⟩,rfl⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.partition1414
#print axioms Erdos366.Skeleton.Neutral.apart1414
#print axioms Erdos366.Skeleton.Neutral.covered1414
#print axioms Erdos366.Skeleton.Neutral.used1414
