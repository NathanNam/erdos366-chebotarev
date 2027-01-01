import SK1803End
import SK1801End
import SK1788End
import SK1783End
import SK1768End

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


open Erdos366.Skeleton.Prime
set_option maxHeartbeats 2600000
set_option maxRecDepth 28000

theorem framed1804 (primes : PrincipalIntervals) : framed7211496 := by
  intro E _ _ _ hi x y _ n _ _ P S L _ _ _ d _ pr cap hp
  obtain ⟨sys,hf,K,p₀,Z,C,shape,current,_,seq,rep,hC,scale,drift,_,_,_,cur,q,
    cost,_,live⟩ := witness1783 d pr cap hi primes hp
  have old := reserve1768 d sys p₀ pr cap Z C shape current K rep seq hC hp scale
    drift cur q (by
      filter_upwards [live] with G runs
      obtain ⟨r,t,j,h,u,_,ht,eq⟩ := runs
      exact ⟨r,t,j,h,u,ht,eq⟩)
  obtain ⟨u,jets,small⟩ := patch1803 d sys p₀ pr cap Z C shape current q old.1 (by
    filter_upwards [live] with G runs
    obtain ⟨r,t,j,_,_,layout,ht,eq⟩ := runs
    exact ⟨r,t,j,layout,ht,eq⟩)
  refine ⟨sys,hf,p₀,(fun G => augment1784 d (q G) (u G)),seq,
    ⟨geometry1784 d q u old.1,reserve1788 d sys pr q u old.2 ?_,jets⟩,
    cost1801 d sys p₀ pr q u cost ?_⟩
  · intro k
    filter_upwards [small k] with G h
    obtain ⟨e,pay,firstBound,_⟩ := h
    exact ⟨e,pay,firstBound⟩
  · intro k
    filter_upwards [small k] with G h
    obtain ⟨e,pay,_,allBound⟩ := h
    exact ⟨e,pay,allBound⟩

theorem remaining1804 (primes : PrincipalIntervals) : remaining1492 := by
  exact calibrationPlan1496 (framed1804 primes)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.framed1804
#print axioms Erdos366.Skeleton.Neutral.remaining1804
