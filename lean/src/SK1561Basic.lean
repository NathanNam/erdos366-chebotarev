import SK1561Fibre
import V68Joint
import CM11Loaded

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


open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.Action Erdos366
open IsDedekindDomain
set_option maxRecDepth 2900
set_option maxHeartbeats 260000
variable (v : FinPlace E)

abbrev branch1561 (g : Gal(E/ℚ)) := branchOf (v := v) (incl v) g

abbrev tuples1561 (j : ℕ) := (g : Gal(E/ℚ)) → Tile.Alphabet (branch1561 v g) j

omit [IsGalois ℚ E] in
theorem promote1561 {p : ℕ} [Fact p.Prime] {F : Type} [NormedField F] [NormedAlgebra ℚ_[p] F]
    [IsUltrametricDist F] [IsAlgClosed F] (sp : Split E p) (f : E →+* F) :
    Function.Injective (fun g : Gal(E/ℚ) => (PPlace.ofHom p (f.comp g.toRingHom)).val) := by
  intro g h eq
  have he := fibre1561 sp (f.comp g.toRingHom) (f.comp h.toRingHom) eq
  exact AlgEquiv.ext fun x => f.injective (RingHom.congr_fun he x)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.branch1561
#print axioms Erdos366.Skeleton.Neutral.tuples1561
#print axioms Erdos366.Skeleton.Neutral.promote1561
