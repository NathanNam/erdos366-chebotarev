import SK989End
import SK991End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {ι U : Type} {u : Ultrafilter ι} (C : Series u) [Fintype U]
    (I : Sector) (Y : ι → Type) [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)]
    (h : U → ℝ)
set_option maxHeartbeats 6700000
set_option maxRecDepth 35000

variable {X : ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)}

theorem mono992 (b : ∀ j, Body (C.lab j) (X j))
    {p q : ∀ j, Body (C.lab j) (X j × (U → Y j))}
    (hw : ∀ᶠ j in u, p j ≤ q j) :
    bill989 C I Y h b p A ≤ bill989 C I Y h b q A := by
  unfold bill989
  apply mk_mono
  filter_upwards [hw] with j e
  exact Costs.cost_mono _ ((Body.sep_tap 0).add_right _)
    ((Body.sep_tap 0).add_right _) (add_le_add le_rfl (add_le_add le_rfl e))

theorem truncated992 {D : Type} [Fintype D] (b : ∀ j, Body (C.lab j) (X j))
    (f : D → ∀ j, X j × (U → Y j) → (C.lab j).K)
    (H : ℝ) (d : D → ι → ℕ)
    (he : ∀ᶠ j in u, ∀ i z, (C.lab j).av (f i j z) ≤ 1) :
    bill989 C I Y h b (fun j => ∑ i, (finite991 (C.lab j) (f i j) (d i j)).atSite (up H)) A ≤
    bill989 C I Y h b (fun j => ∑ i, (Leg.power (C.lab j) (f i j)).atSite (up H)) A := by
  exact mono992 C I Y h b (he.mono fun j h' =>
    total991 (C.lab j) (fun i => f i j) (fun i => d i j) H h')

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.mono992
#print axioms Erdos366.Skeleton.Neutral.truncated992
