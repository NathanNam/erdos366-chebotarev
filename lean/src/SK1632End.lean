import SK1632Law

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


open scoped NumberField
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000

theorem proof720 : spectral720 := by
  intro E _ _ _ x y P S L _ _ _ n d sys p₀ pr cap Z C shape current K hp rep hC hc sel
  obtain ⟨q,hu,live⟩ := family1597 d sys p₀ pr cap Z C shape current
    (fun _ r => sharpRun1552 d sys p₀ pr cap Z C shape current K r) sel
  refine ⟨q,live,?_⟩
  intro T ε he
  filter_upwards [live,allSubsets1603 d sys p₀ pr cap q hc hu ε he,
    subsets1632 d sys p₀ pr cap Z C shape current hp hc rep hC K T he] with G hG upper sh j
  refine ⟨upper j,?_⟩
  obtain ⟨r,t,sharp,ht,eq⟩ := hG
  rw [eq j]
  exact sh r sharp t ht j

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.proof720
