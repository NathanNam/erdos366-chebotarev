import SK148Monomial
import SK147Portal
import OAI.NumberTheory.Beal.Bose.Existence
import OAI.NumberTheory.Beal.Profile.ProductFrobenius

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


attribute [local instance] Cone.costs bose

/-- Prices 9.5 in the original context, before rescaling. Transport
both the typing and the supply to the generic argument. Frobenius
acts there at the local valuation of p. Descend the resulting
supply to the very same context and its powered argument. -/
theorem power237 : Erdos366.Register.Supply.p9_5 := by
  intro B _ _ p L C _ _ Γ I a g hg he q hq x hx
  obtain ⟨v, _, hv⟩ := hq
  let W : World L.series := Internal.World.ofCtx Γ
  let X : W.Val L.R := fun i w => x i (Internal.World.generic Γ i w)
  have hX : W.Has (L.raster I .id a (fun r => g (q * r))) X :=
    Internal.World.has_iff.mpr
      ⟨Internal.World.generic_typed hx.1, Internal.World.generic_supplies.mpr hx.2⟩
  have hY := LocalModel.H.has_raster_frob (L := L) hg he q ⟨v, hv⟩ hX
  refine ⟨?_, ?_⟩
  · exact Filter.Eventually.mono hx.1 fun i hi => hi.post (fun z => z ^ q)
  · exact Internal.World.generic_supplies.mp (Internal.World.has_iff.mp hY).2

example : Erdos366.Register.Supply.p9_5 := power237

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.power237
