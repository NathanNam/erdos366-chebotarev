import SK1151End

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


open Gauss MvPolynomial
set_option maxHeartbeats 1900000
set_option maxRecDepth 42000
variable {X J F B ν : Type} [Field F] [Field B] [Finite ν]
    (T : Trial F J X) (m : J → ν) (Q : Arena F B) (p : PriceAt B)
    (w : ν → ℝ)

def auxBody1155 : Body p.lab X :=
  let Y := embed1105 T m
  ∑ i, (Y.leg Q p w i).atSite (Y.site i)

theorem generate1155 :
    (auxBody1155 T m Q p w).Gen (T.gears.mapCoeff (eval₂Hom Q.emb (Q.x w ∘ m))) := by
  have he : (embed1105 T m).gears.mapCoeff (Q.eval w) =
      T.gears.mapCoeff (eval₂Hom Q.emb (Q.x w ∘ m)) := by
    change (⟨T.gears.idx,T.gears.lay, fun x k => Q.eval w
        ((embed1105 T m).gears.coeff x k)⟩ : Fam B X) =
      ⟨T.gears.idx,T.gears.lay,fun x k => eval₂Hom Q.emb (Q.x w ∘ m)
        (T.gears.coeff x k)⟩
    congr 1
    funext u k
    exact (congrArg (Q.eval w) (embedCoeff1116 T m u k)).trans
      (eval₂Hom_rename _ _ _ _)
  rw [← he]
  exact (embed1105 T m).gears_gen Q p w

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.auxBody1155
#print axioms Erdos366.Skeleton.Neutral.generate1155
