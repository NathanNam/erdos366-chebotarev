import SK1406End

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
local notation "edge" => edge912 I₀ (reciprocal1406 g) t

local notation "H₀" => page1406 T Q k g a ht
local notation "P₀" => sector1406 T Q k
local notation "B₀" => band1406 T Q k g ht

theorem legs1407 (c : Column911 D n) :
    let u := cell1405 T Q k c
    full1162 H₀ u ∧ ((H₀).w u).cut.I = (Q.block c.1.1).sector ∧
      ((H₀).band u).lo = edge c k.val ∧ ((H₀).band u).hi = edge c (k.val+1) := by
  obtain ⟨s,rfl⟩ := (divide917 k).surjective c
  dsimp only
  erw [cell1405,(divide917 k).symm_apply_apply]
  rcases s with y | ⟨z,i⟩
  · have hf := zero1402 T ix ρ k.val a P₀ B₀ y
    have hb : (H₀).band ((ix).symm (.inr y)) = B₀ y := by
      simp only [page1406,pack1392,Equiv.apply_symm_apply,Sum.elim_inr]
    refine ⟨hf.1,hf.2,?_⟩
    rw [address1405,hb]
    exact ⟨rfl,rfl⟩
  · obtain ⟨hf,hc⟩ := (Q.block i.1).full i.2
    have hh := slots917 k z i I₀ (reciprocal1406 g) t
    rw [slots1406 T Q k g z i] at hh
    refine ⟨full1402 T ix ρ k.val a P₀ B₀ z (letter1405 T Q i) hf,?_,?_⟩
    · exact (congrArg Cut.I (cut1401 T ix ρ k.val a P₀ B₀ z (letter1405 T Q i))).trans hc
    · have hb := band1401 T ix ρ k.val a P₀ B₀ z (letter1405 T Q i)
      exact ⟨(congrArg Band.lo hb).trans hh.1.symm,(congrArg Band.hi hb).trans hh.2.symm⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.legs1407
