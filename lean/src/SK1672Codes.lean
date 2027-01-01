import SK1668Tile
import SK1653End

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
open scoped NumberField BigOperators
set_option maxHeartbeats 830000
set_option maxRecDepth 12000
variable (v : FinPlace E) (j : ℕ) (Q : Finset ℕ)
omit [IsGalois ℚ E]

abbrev residueSlots1672 (K : Type) [Field K] [NumberField K] (f : Finset ℕ) :=
  Σ q : ↥f, PPlace K q.val

abbrev alphabet1672 : Gal(E/ℚ) ⊕ residueSlots1672 E Q → Type :=
  Sum.elim (fun g => Tile.Alphabet (branch1561 v g) j) (fun x => rf186 x.2.val)

abbrev codes1672 := (i : Gal(E/ℚ) ⊕ residueSlots1672 E Q) → alphabet1672 v j Q i

theorem finite1672 (i : Gal(E/ℚ) ⊕ residueSlots1672 E Q) :
    Finite (alphabet1672 v j Q i) := by
  cases i <;> simp only [alphabet1672,Sum.elim_inl,Sum.elim_inr] <;> infer_instance

theorem nonempty1672 (i : Gal(E/ℚ) ⊕ residueSlots1672 E Q) :
    Nonempty (alphabet1672 v j Q i) := by
  cases i <;> simp only [alphabet1672,Sum.elim_inl,Sum.elim_inr] <;> infer_instance

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.residueSlots1672
#print axioms Erdos366.Skeleton.Neutral.alphabet1672
#print axioms Erdos366.Skeleton.Neutral.codes1672
#print axioms Erdos366.Skeleton.Neutral.finite1672
#print axioms Erdos366.Skeleton.Neutral.nonempty1672
