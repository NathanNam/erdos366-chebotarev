import SK1061End
import OAI.NumberTheory.Beal.Degree.LegSum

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


open Matrix Finset
attribute [local instance] Cone.costs
variable {D X : Type} [Fintype D] (L : PriceModel)
    (T : Matrix D D L.K) (u : D → L.K)
    (hT : small701 L.av 1 T) (hu : ∀ i, L.av (u i) ≤ 1)
    (y f : D → X → L.K)
    (he : ∀ x, (fun i => f i x) = T *ᵥ (fun i => y i x) + u)
set_option maxHeartbeats 1000000
set_option maxRecDepth 39000

include hT hu he in
theorem affine1062 (n : D → ℕ) (a : Plane) :
    ∑ i, (finite991 L (f i) (n i)).atSite a ≤
    ∑ i, (finite991 L (y i) (∑ j, n j)).atSite a := by
  let M := ∑ k, finite991 L (y k) 1
  have hy (k : D) : y k ∈ M.space := by
    have h : finite991 L (y k) 1 ≤ M := Finset.single_le_sum
      (f:=fun j => finite991 L (y j) 1) (fun j _ => Leg.nonneg _) (mem_univ k)
    apply Leg.le_iff.mp h
    simpa using (generated991 L (y k) 1).mem ⟨1,by decide⟩
  have hf (i : D) : f i ∈ M.space := by
    have ha : f i = (∑ k, T i k • y k) + (fun _ => u i) := by
      funext x
      rw [Pi.add_apply,Finset.sum_apply]
      exact congrFun (he x) i
    rw [ha]
    exact M.space.add_mem (Submodule.sum_mem _ fun k _ => L.smul_mem (hT i k) (hy k))
      (M.const_mem _ (hu i))
  rw [← Leg.place_sum,← Leg.place_sum]
  apply Leg.atSite_mono
  refine le_trans (Finset.sum_le_sum fun i _ => powers1061 L (f i) M (hf i) (n i)) ?_
  rw [← Finset.sum_smul]
  unfold M
  rw [Finset.smul_sum]
  exact Finset.sum_le_sum fun i _ => by simpa using multiple1061 L (y i) 1 (∑ j, n j)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.affine1062
