import SK1432End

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

local notation "I₀" => interval1392 T Q
local notation "at₀" => letter1405 T Q
variable (B : labels1392 T Q → Band)

def spread1433 (i : Fin T.m) : Band :=
  if h : i ∈ used1403 T Q then B (Classical.choose h) else T.band i

def change1433 : Test1162 K := {T with band := spread1433 T Q B}

theorem hit1433 (z : D) : (change1433 T Q B).band (at₀ z) = B z := by
  have h : at₀ z ∈ used1403 T Q := ⟨z,rfl⟩
  change spread1433 T Q B (at₀ z) = _
  rw [spread1433,dite_eq_left h]
  exact congrArg B (Q.disjoint (Classical.choose_spec h))

theorem miss1433 {i : Fin T.m} (hi : i ∉ used1403 T Q) :
    (change1433 T Q B).band i = T.band i := dite_eq_right hi

theorem narrow1433 (hb : ∀ i, B i ≤ I₀ i) (j : Fin T.m) :
    (change1433 T Q B).band j ≤ T.band j := by
  by_cases h : j ∈ used1403 T Q
  · obtain ⟨i,rfl⟩ := h
    exact (hit1433 T Q B i).le.trans (hb i)
  · exact (miss1433 T Q B h).le


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.spread1433
#print axioms Erdos366.Skeleton.Neutral.change1433
#print axioms Erdos366.Skeleton.Neutral.hit1433
#print axioms Erdos366.Skeleton.Neutral.miss1433
#print axioms Erdos366.Skeleton.Neutral.narrow1433
