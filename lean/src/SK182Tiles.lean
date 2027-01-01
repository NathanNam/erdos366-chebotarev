import SK178Tile
import AM21End
import SK158Head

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Erdos366.Cells Erdos366.GraphLift OAI.NumberTheory.Beal.Jets
variable (b : Stage d) (v : FinPlace E) (e : E →+* ℂ_[v.resPrime])

def tileG182 (j : TileIndex178 d) := tileAut d j.1 j.2
def tileQ182 (j : TileIndex178 d) := tileOrder d j.1 j.2
def tilePos182 (j : TileIndex178 d) := b.xOrd (.inl j.1)
def graphRows182 (i : Fin (Fintype.card (Padded d))) (j : Fin (Fintype.card (Coord n S))) :=
  b.rows (b.xOrd.symm i) (b.yOrd.symm j)
def branch182 (g : Gal(E/ℚ)) := Erdos366.Action.branchOf (v := v) e g

abbrev slot182 (g : Gal(E/ℚ)) (u : ℝ) :=
  Original (tileFamily178 d v.resPrime) (tag (v := v) e (tileG182 d))
    (tileQ182 d) u (branch182 v e g)

omit [IsGalois ℚ E] in
theorem injectBranch182 : Function.Injective (branch182 v e) := by
  intro g h he
  ext z
  exact e.injective (DFunLike.congr_fun he z)

theorem separate182 :
    Erdos366.Depth.Separate (v := v) (tileFamily178 d v.resPrime)
      (tileG182 d) (tilePos182 d b) := by
  rintro ⟨i,j⟩ ⟨r,s⟩ hpos hg u hj hs
  obtain rfl : i = r := Sum.inl.inj (b.xOrd.injective hpos)
  exact congrArg (Sigma.mk i) (tilePieces d i v j s hg u hj hs)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tileG182
#print axioms Erdos366.Skeleton.Neutral.tileQ182
#print axioms Erdos366.Skeleton.Neutral.tilePos182
#print axioms Erdos366.Skeleton.Neutral.graphRows182
#print axioms Erdos366.Skeleton.Neutral.branch182
#print axioms Erdos366.Skeleton.Neutral.slot182
#print axioms Erdos366.Skeleton.Neutral.injectBranch182
#print axioms Erdos366.Skeleton.Neutral.separate182
