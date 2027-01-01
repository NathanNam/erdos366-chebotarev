import SK1408End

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
set_option maxHeartbeats 2000000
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

def promote1409 (c : C₀) : Column911 D n := (⟨b,c.1⟩,c.2)

def active1409 (z : J) (i : I₁) : C₀ :=
  (i,(column917 k z (⟨b,i⟩ : D)).2)

theorem inj1409 : Function.Injective (promote1409 T Q (n:=n) b) := by
  intro c d h
  have he := congrArg Prod.snd h
  have hf : (⟨b,c.1⟩ : D) = ⟨b,d.1⟩ := congrArg Prod.fst h
  exact Prod.ext (eq_of_heq (Sigma.mk.inj hf).2) he

theorem cost1409 (z : J) {κ : ℝ} (hk : 0 < κ)
    (hi : Function.Injective (fun c : Column911 D n => edge c (k.val+1))) :
    @feasible918 Unit (J → T.X) (H₀).fx I₁ _ _ (fun _ => ())
      (fun i : I₁ => edge (column917 k z ⟨b,i⟩) k.val)
      (fun i : I₁ => edge (column917 k z ⟨b,i⟩) (k.val+1))
      (fun i : I₁ => (Q.block b).sector.mass / edge (column917 k z ⟨b,i⟩) k.val)
      (fun i : I₁ => (Q.block b).sector.mass / edge (column917 k z ⟨b,i⟩) (k.val+1))
      (fun x i => signals1408 T Q k g ht a v x (column917 k z ⟨b,i⟩))
      (price510 T (Q.block b) κ v (φ v) / (κ * (ρ z).val)) := by
  have eh (i : I₁) := slots917 k z (⟨b,i⟩ : D) I₀ (reciprocal1406 g) t
  have hl (i : I₁) : edge (column917 k z ⟨b,i⟩) k.val =
      (ρ z).val * (T.band ((Q.block b).col i)).lo := by
    rw [(eh i).1,slots1406]; rfl
  have hu (i : I₁) : edge (column917 k z ⟨b,i⟩) (k.val+1) =
      (ρ z).val * (T.band ((Q.block b).col i)).hi := by
    rw [(eh i).2,slots1406]; rfl
  simp only [hl,hu,active1408,letter1405]
  refine copy1400 T (Q.block b) v (φ v) z (ρ z) hk ?_
  intro i i' h
  have hc := hi ((hu i).trans (h.trans (hu i').symm))
  have hf : (⟨b,i⟩ : D) = ⟨b,i'⟩ := congrArg Prod.fst hc
  exact eq_of_heq (Sigma.mk.inj hf).2


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.promote1409
#print axioms Erdos366.Skeleton.Neutral.active1409
#print axioms Erdos366.Skeleton.Neutral.inj1409
#print axioms Erdos366.Skeleton.Neutral.cost1409
