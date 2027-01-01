import SK175Selected
import CM11Places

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


open Erdos366.BatchGate
set_option maxHeartbeats 220000
set_option maxRecDepth 3000

omit [IsGalois ℚ E] in
theorem fibre1561 {p : ℕ} [Fact p.Prime] {F : Type} [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] (sp : Split E p) (f g : E →+* F)
    (h : (PPlace.ofHom p f).val = (PPlace.ofHom p g).val) : f = g := by
  let w := PPlace.ofHom p f
  have deg : w.val.deg = 1 := by
    rw [FinPlace.deg,(sp w.val w.property).1,(sp w.val w.property).2,one_mul]
  have unique := (Nat.card_eq_one_iff_unique.mp ((w.card_fiber F).trans deg)).1
  have e : PPlace.ofHom p g = w := Subtype.ext h.symm
  exact congrArg Subtype.val (unique.allEq ⟨f,rfl⟩ ⟨g,e⟩)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fibre1561
