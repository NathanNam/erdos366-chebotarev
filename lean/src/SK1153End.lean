import SK1116End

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


open Gauss
open OAI.NumberTheory.Transcendence.Tensor
set_option maxHeartbeats 2200000
set_option maxRecDepth 48000
variable {F X ν : Type} [Field F]
    (T R : Trial F ν X) (L : PriceModel)
    (A B : Body L X) (g : X → T.gears.idx → L.K) (h : X → R.gears.idx → L.K)

theorem placed1153
    (ha : A.Gen (⟨T.gears.idx,T.gears.lay,g⟩ : Fam L.K X))
    (hb : (⟨R.gears.idx,R.gears.lay,h⟩ : Fam L.K X) ∈ B.lower)
    (q : X → (append1104 T R).gears.idx → L.K)
    (hq : ∀ u k, q u k = g u (split1116 T R k).1 * h u (split1116 T R k).2) :
    (⟨(append1104 T R).gears.idx,(append1104 T R).gears.lay,q⟩ : Fam L.K X) ∈
      (A+B).lower := by
  rw [ha.add B.out_gen]
  refine ((Fam.sim_refl (⟨T.gears.idx,T.gears.lay,g⟩ : Fam L.K X)).tmul
    (B.out_gen.sim hb)).trans ?_
  refine Fam.sim_pull (split1116 T R) ?_ hq
  intro a i j hij
  exact ⟨fun k => hij (.inl k),fun k => hij (.inr k)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.placed1153
