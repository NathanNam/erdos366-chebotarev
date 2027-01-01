import SK255Body
import SK382End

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


open OAI.NumberTheory.Transcendence.Tensor
open Gauss PowerPrice Erdos366.Hermite
variable {F X ν S₀ : Type} [Field F] {L₀ : PriceModel}

theorem fold392 (T : Trial F ν X) (a : Plane) (ht : ∀ i, T.site i = a)
    (M : Leg L₀ X) (W : X → T.gears.idx → L₀.K)
    (hm : ∀ k, (fun x => W x k) ∈ M.space) :
    (⟨T.gears.idx,T.gears.lay,W⟩ : Fam L₀.K X) ∈ (M.atSite a).lower := by
  obtain ⟨I,f,hf⟩ := M.exists_gen
  rw [hf.atSite a]
  have hs := hf.sim a (g := fun k x => W x k) hm
  refine hs.trans ?_
  refine Fam.sim_pull (fun j => j) ?_ (fun _ _ => rfl)
  intro s i j hij h
  exact funext fun k => hij k (h.trans (ht k).symm)

variable [Algebra ℚ L₀.K] [Finite X] [Fintype S₀]

theorem leg392 (hq : ∀ q : ℚ, L₀.av (algebraMap ℚ L₀.K q) ≤ 1)
    (B : ℕ) (y : S₀ → X → L₀.K) (Z : Matrix S₀ S₀ L₀.K)
    (hy : ∀ i x, L₀.av (y i x) ≤ 1) (hz : ∀ i j, L₀.av (Z i j) ≤ 1)
    (m : S₀ → L₀.K) (hm : ∀ i, L₀.av (m i) ≤ 1) (k : S₀ →₀ ℕ) :
    (fun x => (∏ i, m i) * hermiteR B (fun i => y i x) Z k) ∈
      (∑ i, Leg.power L₀ (y i)).space := by
  let M := ∑ i, Leg.power L₀ (y i)
  obtain ⟨hM,hi⟩ := signals255 L₀ y hy
  have hp : L₀.av (∏ i, m i) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => L₀.av.nonneg _) (fun i _ => hm i)
  exact hM.mul_mem (M.const_mem _ hp) (signalLeg255 M hM hq B y Z k hi hz)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fold392
#print axioms Erdos366.Skeleton.Neutral.leg392
