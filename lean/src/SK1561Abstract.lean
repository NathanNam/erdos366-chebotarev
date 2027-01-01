import SK1561Basic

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


open OAI.NumberTheory.Beal.Jets
attribute [local instance] OAI.NumberTheory.Beal.Jets.instFactPrimeValNat_oAI
open Erdos366.BatchGate Erdos366.SplitDigits Erdos366.Action Erdos366
set_option maxRecDepth 2300
set_option maxHeartbeats 300000

omit [IsGalois ℚ E] in
theorem abstract1561 (p : Nat.Primes) (sp : Split E p.val) (f : E →+* ℂ_[p]) :
    Function.Injective (fun g : Gal(E/ℚ) => Tile.place (q:=p) (f.comp g.toRingHom)) := by
  exact promote1561 (p:=p.val) (F:=ℂ_[p]) sp f

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.abstract1561
