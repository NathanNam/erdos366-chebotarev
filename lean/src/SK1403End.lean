import SK1402End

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

open Asymptotic
variable {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

variable {J Y : Type} [Fintype J] {m : ℕ}
    (e : Fin m ≃ (J × Fin T.m) ⊕ Y)
    (g : J → Factor) (j : ℤ) (a : ℝ) (p : Y → Sector) (B : Y → Band)

local notation "Pack" => pack1392 T e g j a p B
local notation "A₀" => Rows.env (tree1392 T J)

open Erdos366.Sim
open scoped BigOperators
variable (σ : K →+* ℂ) (i : J) (u : Fin T.m)
local notation "idx" => e.symm (Sum.inl (i,u))

def ungrouped1403 (R : Set (Fin T.m)) (r : Fin T.m → Option (InfinitePlace K → ℝ))
    (u : Fin T.m) : ℝ :=
  if u ∈ R then 0 else match r u with
    | none => modeM1162 T u σ
    | some _ => (T.w u).cut.I.mass * Real.log 5 / (T.band u).lo

def used1403 := Set.range (fun z : labels1392 T Q => (Q.block z.1).col z.2)

def lifted1403 : Set (Fin m) :=
  {x | (e x).elim (fun t => t.2 ∈ used1403 T Q) (fun _ => True)}

theorem cost1403 :
    (g i).val * ungrouped1403 Pack σ (lifted1403 T Q e) (mode1402 T Q e) idx =
      ungrouped1403 T σ (used1403 T Q) Q.r u := by
  have h : idx ∈ lifted1403 T Q e ↔ u ∈ used1403 T Q := by
    simp only [lifted1403,Set.mem_ofPred_eq,e.apply_symm_apply,Sum.elim_inl]
  unfold ungrouped1403
  erw [if_congr h rfl rfl]
  split
  · exact mul_zero _
  · have hz : mode1402 T Q e idx = Q.r u := by
      unfold mode1402
      rw [e.apply_symm_apply]
      rfl
    erw [hz]
    cases Q.r u with
    | none => exact ordinary1401 T e g j a p B σ i u
    | some V => exact shifted1401 T e g j a p B i u

theorem combine1403 [Fintype Y] :
    (∑ u, ungrouped1403 Pack σ (lifted1403 T Q e) (mode1402 T Q e) u) =
      ∑ i, (∑ u, ungrouped1403 T σ (used1403 T Q) Q.r u) / (g i).val := by
  let z : Fin m → ℝ := ungrouped1403 Pack σ (lifted1403 T Q e) (mode1402 T Q e)
  change (∑ u : Fin m, z u) = _
  rw [← Equiv.sum_comp e.symm z, Fintype.sum_sum_type,Fintype.sum_prod_type]
  have h (y : Y) : z (e.symm (.inr y)) = 0 := by
    unfold z ungrouped1403
    exact ite_eq_left (show e.symm (.inr y) ∈ lifted1403 T Q e by
      simp only [lifted1403,Set.mem_ofPred_eq,e.apply_symm_apply,Sum.elim_inr])
  simp only [h,sum_const_zero,add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eq_div_iff (g i).property.ne',mul_comm,mul_sum]
  exact Finset.sum_congr rfl fun u _ => cost1403 T Q e g j a p B σ i u


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ungrouped1403
#print axioms Erdos366.Skeleton.Neutral.used1403
#print axioms Erdos366.Skeleton.Neutral.lifted1403
#print axioms Erdos366.Skeleton.Neutral.cost1403
#print axioms Erdos366.Skeleton.Neutral.combine1403
